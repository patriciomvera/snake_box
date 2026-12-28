import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18ff1862e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xbe15c29847) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e434859) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13a2540e815)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61742d84b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043e879) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619431823) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x133836))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce19c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x112a23)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xde19c2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c6589b)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x63e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c72869)) (.fork (leaf 0x19e27c4788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ca38c52865)) (.fork (leaf 0x14624c41803) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xd219431845) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16a2744a815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b44682d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(finish h)⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21642a849) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce38c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x19222424809)) (.fork (leaf 0x14227448821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x111197) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b9)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xee1a433827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x20220438841) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5602c)) (.fork (leaf 0x14227c4781f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd219c32863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43a85d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de39c718a7)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xea1b432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456831) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x104147) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762744d81b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x10aa13) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11218f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b452825) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742d855) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x610a212422843084)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ea1e43a865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [60, 50, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642a819) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x202384688a1)) (.fork (leaf 0x1021fc3785f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1a626c49883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde19c27847)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x10615d) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b435865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10e1a1) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b5)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xae14c23817) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744680d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0x130830))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1b61742d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c861) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x87)) (.fork (leaf 0x14227c4b81f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb215c2a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842e821) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x14224446889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x107151) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13623445883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1a432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10d18f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e636c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239452865)) (.fork (leaf 0x18628c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1b43584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10614b) (leaf 0x7506a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a232462889)) (.fork (leaf 0xca18c22825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3746d89b)) (.fork (leaf 0xea1cc32855) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45b899)) (.fork (leaf 0xf21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431823) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13625449883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2444688b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d452895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bd)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a3144684d)) (.fork (leaf 0xd219c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b616c2984b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da39471865)) (.fork (leaf 0x14622c41803) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5a034)) (.fork (leaf 0x17e2844f81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xde1ac33863)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43683d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10613d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c434831) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xda19422825) (leaf 0x12789e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18e31461883)) (.fork (leaf 0x1021842f859) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x105603262))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c718c7)) (.fork (leaf 0x15226444809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61bc3584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b61742d853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e478881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d45683d)) (.fork (leaf 0x10915d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744888d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15629451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b3)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e434839) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3446688d)) (.fork (leaf 0xde1a433847) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc217c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c871) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0x12c828))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe61ac33863) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642b855) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10a17b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0x123816))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219422825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1bc33863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe15c2781f) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d2394628a5)) (.fork (leaf 0x18624c41803) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3686b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10314b) (leaf 0x73066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232463889)) (.fork (leaf 0xea19431825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f45682d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d877) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431843) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394668ad)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb615429843) (leaf 0xda19426845)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x114197) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bb)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239471865)) (.fork (leaf 0x12622c41803) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x5702e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda1ac32863)) (.fork (leaf 0x1da2b45582d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43685d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0x10218428821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16228448889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x132834))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c71867)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12222408809)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x13583a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x105147) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f85d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x11318f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19224444809) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3783f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xd619431823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10e1ed)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10815d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a23346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ea2d452895) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b7)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c29817) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da374668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b617c2d853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043c841) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4e01c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac5282d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d83d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de37c688cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239454869)) (.fork (leaf 0x16224446889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x109151) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c638a7)) (.fork (leaf 0x15623445883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61cc3583b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee19c31827) (leaf 0x129822))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a473869)) (.fork (leaf 0x11018f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc35867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea39462865)) (.fork (leaf 0x13224444809) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61b43584b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10714b) (leaf 0x2102202402803004)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b232462889)) (.fork (leaf 0xea1b434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10e195) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3345686d)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45689d)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x120810))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15a2744688b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee19c2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bf)) (leaf 0x17e2dc53897)) (.fork (leaf 0xee15c23817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1a433847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762744d893) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x18622c41803) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b45282d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f42e83d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c428831) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20230440841)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba1542681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ce38c63867)) (.fork (leaf 0x15626c45883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x10d197) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e22c456831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b627c4d893) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f851) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c71867)) (.fork (leaf 0x19226444809) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2581b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x108133) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043f879) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619431843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde1ac2784b)) (.fork (leaf 0x10f1ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd6212842104cd0f8621185e5082d0f7e56083dd840e2d2a1edcaef156a2cca1ecc009157e2c3459c43d795d62c1457343d5929230044a643d395ea2be41f243d1948e292413243cb92b2254c13943c98c2e08e414343c78d02256448c43c58962172a1e0c73b168d0eee39f8b4687730cf413043b782ae056413343b396a2269412a89a8874f2d1c237809102410e96800901086370c6c71d43a3863638e21d0c31b1c6d0e7e18d8e3487370c6c71942cf859e353a1cac2cf1a990e3e1678d4a871b0b3c6a44389859e351a169c2d31a810e1e1698d3e87030b4c69e436f85a634ea1b6c2d31a710b5e16b8d2286d70b5c690436985ae347a1b3c2d71a390d5e16b8d1a86ab002c689435385da32f21a8c2ed19750d0e1768cb886770bb465b433785b2326a170c2e119150cd61708c8885c70b8c63e42f185c631ea16acc6d05e20b5462f433185e2316a197cb410da90cb65a2869283272cfc0c94099967e0262195c9ed180e27c2194caf50d9e201a193c0af064b124c0a443239312287c4f543218e4a217a18fc3c104c10c7645a8a8d11bd0c6e71780011c610c6669287991a4d0c5e4118825104e20a4139896d12de2d8218ac20516950c360a48047029d0c0614c897d132a2d44048808a85cb0eac210830308350b7e6498c9505b71b445a642d79a2e0a8468c42d39a6a34dc0d8cb4b03610b466928b9f1a4d0b3e6a182a51a8905066818d0119ae2e6466c4133826633b2005c00b19fa33b4166800b05ce0bb467e8141195a32f4667800b05da0b6467e814119fe33946738cd719b2332c65d830119550b366608b95198505066768ca3170e3292005c30d02820bb465f82e719620b9465082e119220b4416782d305ae0b6c166800b201e4034610400b801630ba166c2cd18790b6e16d8c4685af0b5c62a42d385a63192167c2cf18e90b4616f8c8282830bb417382d905c20b8c6698cd51982330c65e8cad195e328c64e8c8b18fa050416a82d118ba317c62c8c4d036e312a0a0cc6d0282319a186c2ed05ce0b646748ceb19ae336417f8ccf197a32bc180cc9b19262e0464a42ff99b2335c6608b9119850bc61788c4904f6312a178c2d118990bb665982a319690b9e16c82e5193d0b6617382ed05b20b541688c6f18e231a462e8c5f18b231340da8c4a85db0b8c63f42e785c23232172c2e505c60b7c64042e585c2323a171cc77000631e2170cc850532321a16fc2cf05b231ca167c2d3059e318a169c2d705a6314a16bc2db05ae311216dc2db05be40348058c1e85bf002c61642db859a30ea16cc2cf05aa3182167c2d3059e3142169c2d705a6310a16bc2d705b2402c8048c1c85b3002c61542d7859a30e216ac2cf05a2313a167c2d3059e3102169c2d305aa40248038c1a85ab002c61442d3859a30da168c2cf187e0b4416990052006305a169c00b18490b461668c32859f0b3c1689007200a3062168c00b184d0b3e61a82cd968630c2005cb3f184500260048bd700150b160048bd500150ace0048bd300150abe0048bd100150aae0048bc70015001e0048baf001500160028b71000d0a960028b6f000d0a8e0028b6d000d000e0028b6b000d00060008b6900050a860008b6700050a660008b65000509ee0008b63000509ce5a28b4116b9099e5a18b3f16b509965a08b4516b1098659f8b4316ad09760058b3b0011095e594800a84ab235c003425391aa001a128c8a70005093e4518002849722840014249913e000a122c8970015090e44a800a8483224c005423f8f62001a11ec7ad000d08b63d5800684571e9400342298f46001a111c7810005080e3bf800284031c1400341ff8e06001a0fec6ff000d07ee37e800683f31bd400341f78d72000a0ecc6b50005073e3578006839b1ab400341cb8d56001a0e4c6a9000d071e3538006838b1a9400341c38d42001a0e0c69f000d06fe34e8006837b19bc00141bb8cd6000a0dcc669000506de3328002836b198c00141b3800e198400241a3800e197c002419b800e19640024197800e195c00241958006195400041878006194c00041838006194400041818006193c000417f80061934000417d8006192c000417b801219140054175801219040054143801218fc005412f8c5a002208ec62b0011046e3138008822f189400441158c020022086c5af001103fe255800881fb129400440fb8946002207cc49b001103d6198800481e70cbc00240c5864a0012061c323000903061738000817f0b9400040bd85c6000205dc2e1000102e616d8008816f0b6400440b585aa0022059c2cf0011029e0e78004813f0734002409383960012044c1c90009021e0e28004810b070c0024083837e0012040c1bd000901fe0c0800080fb05fc000407b818a001203cc0c3000901de060800480eb02f4002407381760012038c0b5000901be059800480db0224000406b810a0002034c0830001019e040800080a701d4002405180e20012027c06f000901360358004808f01a4002404580ce0012017c02f000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1996477834713d9198e00282668cc338541658e128cbf378c6ea8bad1bad1976751895b1d49196e5a381211716047a32cc8ef13d5195e0d7852a8cab0bec5a8465396aa131c328c5950ac1193e50d89ea8c9b117c23982290655183e1e5860f04e5082e1058b4a8c972bbc5758b608c0712745b08aeb15c915862b48bbd0ac10d56374842c86a3166c2b642cb85962d2a19bc29705110bfe11d823904c10bb62d0860285cf09ec33842d98a6611e216bc7910ff90b4e3ce882510350b464bf897b04c90b3e0a68b8502a504ce211841f16bd04b64f78c0913d5002e168864b059e0b4c1708d3305ae0d4419b800b05b20b9c1768d131a02345466082ff025a330c6608d031a02324c64a80ef0e5e2d1a096cc9b195e04cc6608d01025a328a099ccbd195632ec6688ce5026633e219bc33719960d540a08ce086a30d540a0835119ca33ec0058d148c9735446ad42d19ade35b43258d5d05a2357a325c2e11a5e0e1c1ca836b9aa23562170c36b0c960d0c67d82e106a2339a325cd11068633d46768d0f1a062e6c680434385c2338c67082ff05c70b5466342e185aa0cdc66642d58686192c32682e105c6192416a464d85be3262325c62719511926633806518d1191e71080071c45191672f80051cc1190e73688ef1cdd190679884971e5d18fe7d385791f5118ee7f882c51fe50d4e7fc80091ff50d4619b8cd106a6189c1738cac866f0d4431d82df066d18ee3138caa85bf324c5a68c9505be10dc5a346399ca60c4c72846378452099447589ea8c6b12bc21a4633969a2bcc317c7970ff918b65a585950c520fd4315c1a70422082a314cb4b042a015c1ee4627994602c465246259a02340c3b8876b04e5081e74e8eb11d663a8c7528e9717863a3a102cb4b040a020c10346238d06281c25546218546099a30fcaf315cd1876185834505d1183e459891c8c17209c41283ca8c132d343cb8b4d15e621f440146078d92201a302c80316990ef63cb8802863f0ef418f40c38826030c20c46038622148a300c7d9169117fe3af82728bf71cf45a3406580ca2d2a2f3c577097213da2f2c5350a6e099a2f1c0d301ae0982266c4cf099a09822e8c9a516a117162ea84b70b95170e2ee82fd14ae13e22bcc57916a917060c7847886970d2c2b345bb96aa15a45df85628b6f0aec1fe45b5861214d42d8c52d1746149a2d7ca1b144a2d822d5c9930e5227aa21fc4bd0abd09263f487ef16c108a64c9843e828f239c1324033932200ca01ac2490067239c4f6402996aa00a401a8033168e128a014c229009e00a4013814702a11626388899313d913267e78fd10992161e57b8b5089c73f5c2fc8fd888fb164c2d8444b939a27241394229845200d40198b470896141223bcba1041108a60148027009e2e145a5858080730f2c48b40379b16367a01ac035169200ac23b8051006a013c014802700662d1c01c8147006e162423e85ab02a22d241148be70b06138c43c8b4c89c72d2c2bf84e3140e2d2415885870b5e0b1438688e316662b3415fca2713ed08a65a58b490b6a08a42718821057e160a2dac86f11020aec14545b186220e122d7cb09162211fc47189168b5716ac5a5447d8052009c0198039006e00d45a48589009e051c23e81508b3b1b7c40e447d968e11f42ce45ad969a1b3c5a8459d968e281c2ce45ab858605522d4cb550986164c2af45a796aa130c2d2c5950abd16765a388e30e1a245c39c875d07950926124824f12291276584849c8a07281c2814589809e00a40138033028e2d2c2c08b47091614122c3c7610fc6226a2c1cb4b041a2e8c1ee44e389c62d222c0c2bb02a515fe5a4822909c6207a2bdc7b90ae31e3c3c3456b96aa15845e585648abf15845aa455d9f760abc7de4505940e14122adcba7051111de23b8b548ab3238c4f945579dea109c77b45539f0e3e2454f8aa104e5153616181528a8f2c24588847e8a8b2e0c0a6451d9d8e3b72289cf3d05563cfa280cfdb0a01141e15d814c8a0b238c24841478052009c028804f170a2d2c2828147041a0f745d145059696053415d45038e2e238c4f744a7894e3f92280c4a71fc5134e2698b5089e71c3439c447b961a2c145b0425184a211ea272cb0d111a2ce2116cb490fb208b43eb44e3847e08f43ea422984522d2226ac5d716bd134e1f48bb507d513465a5859b07b9132e7c385391f1113267e785dd1fa112ae48a8c03122512a64e58b60894f3f7c1598fe08457239c4c888ab115108a6114822b0fa9129650384908947186c50388e3092112861e88ade893f255c5568916893b2c445b0449b8e221cda24cc8e3088908361068b4a89231c34244ca2713dd120643c8b4c83ff07fc11e827288ff25544ab8b6088fb21e45a6447b8406099223cc4fb176a13f223bcab701322f342b14475928e300c4a2446d968e21bc04d4099956e0262235cb490faa245c11f83ca88cb264c38886ba88c714a45dd852a888b262450f89f488872c5440c443f9322099221ec2b30c09067615d828e81372d1c50387170e6d0266257856680332d1c16d8b49001e00345a680990f32026c0c98019033910e613983cb1182253221bc0970da62d4221ac4f709fe022429a826688632d2c0d7859506290ee61a083b8885b2c5c40c442985421e343c3440d95ea2b82202c18f07e90ff61478bab0515) (ReplayFast.packedGroup 6 0x1c166b18d7c8c73034c6bb439b9ac635da1b7c36f0e723b4a1b7c36f0e6e3b021b7c36f0e6a3aaa1b7c3350e663a5219ac639066a0dbc1cd8e448c7318e474043358dae0cd43978e088daf1b5c3938df28daf18fc38c8ddc8c7f18ec3878dc68c7718ec3848db28c770e243838da087130d5c3828d8c86af034c1c48d7881a70db41ab8d64813302645aa408b8532034c0488231011515ee1508a450af517f643d82c514222ad457f8b328abb2cb436b41998bfa066216ac2d50e910bc616a8cf105e218fc684436d85aa0db431d8cf289931574264473f8aba1cfa39dc73b0e7d1e6e7c28f968f1f3e0c7cb478b9f0a3e523c4cf831f291e1e7ac8f6e8f0b3d647b647839e360e8a3c0cef31e111dfe7788f088efb3bcc783477b9de23c1a3bccec71dbd1dde7648ede8eeb3a7c75a47739d423ad23b8ce9f1d6d1dbe7508eb68ed30e3c74547318e623a3218dcdfd06351d8e6ff831a8eb7374c6f347599ba2379a3aacdd31bd11d466d38dbc8e9f36a46df400b801636623a5c00b1b2d1d26678836c85ab1d2416a8cc88e93331466f43539fd20d4a1cacfe706a50e1e7f48fec86d73f9c7f642cd859a3602198c2cd1afd002e166800b1b050b861988d66859b1d241b58395070e0b341708d308e930cc46b54743866235a21a9cfeb06a5129e7ee84a689933f34264473f9f961322349cfc90d251cf67e386928abb3e942ae473b9f461572324cfa10c9119067cf86488c4f3e6c31343a39e5a0e8a1d0cf2b0741144e79485130c823cda289c5131e891ce675e87379d4e1cd674887338c7239f21c7ce4d071d1cc6727838e871b392c1c643819c920e02322ce470701190e721836e8c730e6c32186451c8218e472a46458c8a398a321c6431ce10c6e708831a86cf383c1b3433b9c1a0cea330ce0b0675191e703833487371cbc1cd86471c0a198470b46478c8e3892397cdef0e4f376438ccdc30e1f36bc384cd9d0e0f3624382cd7507130d5c6b0436d9a0e0bc21abc63f0e0a0e241b68d291a0a0d5a382cd511aa518fe677863b998a336a16fcc5905bd0e9662b82de86a70e941a9863b1fed0d4e1a98ffe874b0e9431f863b1fe918fe1a98ffc8abb15747dc863f1f5d15762ae8fc28c9319247db863f1f5919262ae8fc08c4f189c7da863f1f55189e2ae8fbe87470e8c3208f3a8747144c7a443a18742190479c43a18a263d1a1cfc39f0c823cd21cfc5131e850e3e1c7839f0c7239721cfc6451cd50e3e3218e78871b0e341c786391cb50e3e3228e68871b190c73b438187020e3431c8e58871b191473343818c8639d21b7c36f070218e472b43818c8a39921b7c6431ce50c6e18d836f0cc2387a1b7c6471c590d9e1d183670cc238721b3c6471c550cee1d0833b0cc2386a19dc6471c510cd61cf83350cc2386219ac6471c4d0cc6198838f059a34b41c043319aa2355a178c2f1071a0dbc1b38d2a85e335446aa42df8676189c16f833505e20cc432447039f62165c7d94701948a1e4416e4185854206a40c246ff800223ac46388a88cab2bcc57c8af50caa13fa30ec0010c391bf615084b5031606122b8c2a10ae11bee14c80ad0115170629b85c08df30a6404883af0115139615081ab030908ae000822a88cb0a6423240098012139218ec00506391bde5798a4315c115862b08b548deb10645dd841a8de7014c02681528de310745c284168ddb27b45f989f48dd72d344028be5100515162a28150818f0a8c06346dd90022d3236dc7ff16991b564028b4c87cb0f945a846d3800222a2157c2af159518c61628630824b04945a346d18e6e2d1a365c735168d1b1639c8b468d83269c5a843d9944a0f62174c00105d11af60588b450dd91aee4d48b508d63000c35846b9854206121f1c3e316a10f9e1f38b5087d30fa45a843ed87da2d42256c2ab09590fae1f58b508d6f0a943db46b58532022a08fc11f168d04a60948b46824304845a3412382462d1a093c127168d00c613d8030841308245a54333800a0cca0f9c1f3169107b60f68b4883df07bc5a441f183e22d222b4c56916a9158e2b18b548acf159c5aa45658aca2d5216ec2a10f0d001e00382dc8d671f6c5a446af8faa2d22356c7dd16911a2e3eb8b488d0f0b14599463d80122ce229fc7fd169914ee14c86ba86d3002431e42e38a7614fc5af404b80961a1c5a442cd86d20b346858d031a021a2c1668d0b028234046818d0d0eca33b46788cdd05c633040748cc28d17057c5a3434399821c9c66142cd8d160d0c67682cd0d5e1a2c35682e319be331419d862705be0cd417886490662315c5bb8c588d5f1a2c5a38cd919ba1ab417142cd99ae337416682e28d5b33040688cc28d570ae4148444b9dea112c77b41eb83d62d22354ca030e2e0caa353c34506920982072c5f7035e0bb2070c0e501c20982352cb4710d21b3c1e046a3969606a418a46a193d630144f8465996aa15a42b38bc10cb11a7e5a581a50422083234ec2c300ba052234dc4bb04c11a6600486130c791a5e5aa85691782159a324c64918d50d0e1a18cf4899313247ea469389923f4a345c34319ed0b7e16f8c968c4f189c653468996a222e450a89a48cfb2d343668671969a209c400438b9d460e2c752466f9baa20ac6eb466d969a20943c988048cd73bd44e08ef68cd3281c01989ed11d20992333c30d04cd))) (q (ReplayFast.packedGroup 6 0x27b24d5cb550afa159a4d4cb4b056e269e0d7820a934b0adc147438b87163a5c73d8e828fd3361410c87e91691268e1d28f8112121e6c39f8641133f129c39e899d8a02266a46ec8e111ca0992459c8270dbe206a3a5c8671699002e18c874b11ba35c445388b300152376198800a914f08646ae470396aa3d2c25e8f4c86333494693870306322d32381c19116910e963818b5485bf0b7c46e8b470d0a0e92451c8a3114e2d423d9cf211e3e1ecc50c8b4693373fbc1a948b385c20b3244bc71f0dc614ea14fc0cd057622ca02ac29f112e14fa014c055005200c24ccc46908e22d7a3e2c2110f8916de06685b6932b224c3ff8266931f0c2421086f092f7340c0af8d0092f3117c22b41d983b206dc13249718e3e1c8c132496f821e04141f2496d80be25ae01d803085b70b6c36783ea906b2c5c2fc841c8ebf2d1c3af867f106a258e5f086c4906b20d45a3494796a222ec4a0c6cf0ba124fe16d86cf09a524ee4998be1065d24e62ca856c926b246c48e86850af207aa197cb4d104a0cba499cb4d104a1e543024253922e094c48a49318d0a00c2431c87f051508f629f823d0db900fe01f80308bbf179423140a18142218a2e6c5df0b9924be41582f08b9b17342e5492796aa15dc2b14925862a01fc3d848578796215c13949238a4614ac184809f04cd226e1e5889a916b0f2c13988b51239248651e8ae292272c544004899913224721c8c39104cd24462f685ca921f02a4045490d8ade2d7a485c2b7050d0fc61f983f10b6121567c0879b10aa24267c884ca920f3dec7c642279b0a089c6c34905834e14dc23148339baa20cc6eb49039ae60e6a47dc5310bae10f247bcb4d104e1b341784875969a21d441186ea91eb176c31848f39daa16767748efe85e32d3436d8bf50db90b561e5860b0b39050616a814105e123c602586830241237e6b983311696364c6ca82191af635741704897852e225c5a648dd874a012c16f48db9d063a5a46ccd850fce361a194c8790651235e092804f0241224e5a88095084a134a10ccd850432361a217cef5085e3bda356cb4904ce1ef402081f28a4f149c5dc852a847f2d345a4829f11261e4c11f86ac91ab2d243c987e70d59234e057814891a30dac1ca48cf9b5a36d2465c2bb051520de6ea88371bad232645686d2918308bc1188260917f028c06348b3852e0a2a455cb4d104a224a454cf7309961e247bf8f9110a9229e71e82fd1c7d229617982608f673c7c3d98f20914738f445d8e3e8a6314cc29848a19172296244fc0bd0a45227614e829516bd21b6411886c913709cc30788b311332f7448d4801904a200244bc7971691225614b8b49053e0ef45a64893969a0a7c14b86050f262d22447c2dd04c9220618785b090ef0af42cfc59f06d121ce46089ba90e30aec0a4486d90522d82432ceed1e05218e04686b490c33c0c78b485d96aa0d1c406485b85760a1a42cc3cb04e623044a74857916a24620e3c68b038e1ab242ac73b0c82129c39e836b0a020e52298c53116bd16de14b85b69093209c13948459b6a3722421c7ed0d5d210648b8bfd123120fe5aa85950abd20f636689ae8b1b14c42c6852a9017209c370881c839b2d1c33f8917101607345f085fa90771b0c29d41cf8d02245c0e7860090732d243c988250dd5072645c89150392247241ac67f0ebe17ea418cb550aee16ea416c57706a120364068b54902f1a0c5598914902b1b9429d4813968e284c3418811968e1b3c43c86d0901f0a5415883fc901b166c2af45dd960617745a847a596a21b343d2480b839a072436248098a7e07f430245a387aa168a402c86710071fec42f42378b2e166c4a24235846e08d43d848018f3a207a3e3c5d50f8d07ce5a481ed173a07ca3ffcb5105f210841f647ad879620c43d647fd8916033c22b47fb8f761ee413247f58cf60b9a3f9c1ab0d71168e0d785f701ca25344a483130b46148a3f8cb510d8e2c043d245718f7215c23d2cb5111721e923f5c2730796230c4a7432f8f2a1b6a04bcb51012e0cba3efca3f148209923eec8af0da51f6e5a886cd0dba080435d47d98aea158a3ebc6df104e1f564108bf9103908862ee85d515c9086e10d822107e91f3611781848f972a345478272812f025c3e4c2db168d11de5a5847707b91f1e2ee8ae08d3712e434d42ef85de0ba206cc03b01b200c23e2c18f03e11f0e17982e88f83084410a83f48f7f06a435c47bd8422085413347b781ce122c22b403d807a00c23dac71d0a751ece2398a1516a11ec61a6834f04c11ebe5218a4504c91eb623f882d07951eae52187a9918a1b4a3d3cf031e0a155c7748ecb1da91e965a889ff0ba10f6e29985e10a590b1650282c510f60f6a094cb4702522dfc09143818aea0ce42b3433b8e121d646f08727063637d419d86430ed237341c08e850e5e1dd46f186471d5e1ccc28e8df91d863b5c1b3838d1d0e3a6c7588ec51db21df477787831e061e1478b878907421cec7ab84a71ed20e1c7bf83531f221404320873c8f47025409247a19ec23df21cfcf511e4a0e7a3a4cefb1e1d1ce61b78eea8e6f3b4477547359da23b92399cea91d7d0cd619a8e928e5f39fc74946479cfe3a621c0c6470701190e32386428e4f376c6f847199bb637da387c63b1b891c266d88dc48e0f36c46e543898712367a069c0d31af9) (q (ReplayFast.packedGroup 6 0x6ac24b80a5029e058c2988b5f0bc214aa27ecb4b16aa0f442ca84bd0ad2185c2b38a5b0356069c57c802315a62d3427e85dd15c92b66020821503e9161e5aa83d1097a1ebc011853515a613f423c858715c92b365a3829711de27d45048ad90bca29ec23c89ff16a129ee0c581e503aa04842c18067005a098249acb551696165425e85770d2e08a42b388ef0da62d2c15d8b5507a2165431487af097a15dc114826500020b6412585690c26183430b8567087a25045a646d393ea2fbc4f544698f5e17945aa8577097a11e427d8b5114061b4c5a642d996aa16542bb85690ace00bc13f80df15dd03465aa8b4b0b2a15dc2b486130c1a185c34b856711de0344581849716aa16542bb85690c26183434b856711de2b3457b82d915f60aec51042d9804615dc14b87c5092e23bc5a882d90316289c57c42d9812a15dc53d81f105b2085c1098b5f02e610cc2348125095a281c4ad8934959b15dc14b87c50d5a2b4c5768acd16a12c0e5a38aff1606037c071827f15dd2c0e5a58595057618a42bb843d12822d32068c577169627d44f58bef168e034414b87c515b21ab45698acd13fe2d42577caef04c125062f2890504ce2b4c2eccae515ea17745a882f909fd10f65a582bb092e01c40168a1f014a053c03b816100f2058c37a85311282178421e85d70bb22c0c5a6494196be085c52d81ab04c20ebc5a88b4d15ea2502581c94116a12bfe50386ec95f727fc3764af9876e067415d8507029e00b4034826095ef178c13f8aef83161fca576c61715ca2bd45a64ad9968e0a5c504875d13fe00ec5a88b47012a04940b9817100f214c4269847903160ebc1304ad38bf216d2566c6ad05f214d411084fe917f0edc45f466d969a21e43364acb969a20941784ac9930e262c1324ac793161b9c29d42e382b6057417183b695731c9455c490d8ae6243232fcde50cbe37046e44ac593fe25f44d88ac380660992560c3ad0bde1712146c28d171a0a1a55dc23315bd2ae64c48a230d410c2e18583ab0f852ade5a3887915512ad60718030935b25f44d64ab184c2178c0184aaf8cee0b9a555c497144e0c3241bc2a1077120ce419883704e52aa65a38a070d061b12553c97d154b280c4f64aa381be2a8251ccded050907b65a4829703d918de31b89ea8f330f4451c419183221e645a44aa181561ad2064c0c90196098254fc48f1ed12a7618886f090d7166c18a468790d62abc3434a9997620fa254bc5950a4514ae2ca852a952b1cac394826495272d4417c8a8889fb1ebc2f284fc952305245c5814a951f28244ff83e8831b2d340c5818d1692219c29f4a8d962e2ba2545c419176e105a544cb5107da2dfc1f34a8585f2099a541c88910312a0650489ec933b129c4ce47c990d21b3c3684437886e1f2253dcb490afa29ea53fcaf515d1292e5258b4a94fb2c545744a7b809207aa53acaf50a7d29b62c5813294c72bcc5744a618646287c31bc8ed0c6d297652187dc94b72d2c1048b7904151cb639688bd0249295e38b88e7940e27b23eec8e70fb9295602282ce94a728244ff83e494a30b2c40f4a4b80ae0b0c18a446d968e1a0c2364a3b947a28e65898ae8917b1c5c0ac8b46845722f41154071829a01c40a44a378e5608a251aca21061a030c1334a338cba3ab240ac71f102928a658a8ade9443055c052814e8ebb04840398122890f0ea406d848712f117fe3ae85fe942f07ac04381ec826b04ec09a86f4942b238c50389ee9423056c0ae8b5e85df0eac18782ee928f02b437c48df8c2e2b82250cb15094111ce22f847311c627d246ec97b06d922ee39087bb0d221fd2454cb5107c62f141f24855944e1c944f547b39412125c21d89f4816b3c0c3088f170f120e8439d848f094e3da44cd8f7f0a023e44320873c816702d405983dc8da72d4457a8946874b0bf446e86d286330e9442a42e1863235cc5a58b491abe08641708d7b1b1d1e1e18c88de8f070e9445447038f661e0a1cfc7030f660e7a313c3a50c4d144e3d985128e870c643a146439146190a322c8a30c890e36451838c8ed3228c3b4433186320cc216fc31905c1034e16f831901a50b3618c82cc86df0b7c451831906de3b9219ac2df0632228c19a470f86320b7c387463f86320b7c31f463985be0c6431c46d786320b7c36b438986320b7c1c4435786320b7c1ab436d86320b7c1b6414186320b7c0a0433b8e06228c1d287b3067518ee18c82df0c76372a3a8c00b0ea11d3e005874e8e730c6445182df0e711cee1d2873a89930e94264473f874a1cfa324c3a50c9119061d286408f0b1c0c3c346118e061e121d0c7b307410e8e3d98f1d074517ce3818f54891f1c0c7ab42fd91760bf45a842c78be6164424782c70c220da2506c71f132627aa505c2670bca0be427c4a0196a20bec22d83a907c926165a88265130a22b42e849fd96920a5c0f548c99582157a092c12716e60492360c8c711911aee3608bfd0d7526164c1898504c927ce2ca81ab0629278658a892195e224824efcb5107520fd426949dd96aa166c2af49419406250221bc4371699275e58b8ade93ab2d4422f84d293a7340c3b28d0091e72d44766855711e5273e15b828c939b21e434549cb85be0c646b983889393280c38a89ec8acb15f42b18bcd0ac9270614b828e937b23b44dbca1f13ed26c647489ad93fe) (ReplayFast.packedGroup 6 0xec475c820315a23f6401680e51d1e1e1c6cd8da50e9e159c15d862d005e0ee403c80df086e067414d853e80f30ec41148aa3106d00be1e882bb00f23ae42ab8ee116aa165425e87af0aee15a430b8fc50d2e3c2c2b38ded09963d747b98f9901f201e475c85571dc23c2c3d78ded07a2132c7ae8f731f3200bc06f8261017a1bc42fb80b481f3067414d80b50c0a06bc2fb80af175a0962072c0790aae3f643c38d9b1b4a1d3c5aa8b4b0b2a15dc2b486171f8a1a5c7858567043237b46b984cb1ee63e641c0837501ca1a9c73d8ea31b822d346d5866f1b721d646e6831b1bc61da46fc8367071a3a1c3b9851d0ef61c0c30887890e76129c4cd85010e7a19047c88f7f1ed2123c1d08f171e063bb476c8ec5040e3a0c32286611bea377c6e48db51b46363c6bd874301f233b406f8cc1028103e61a184a3017f2d1c66c88dc80f3380c14d8e00805b2d545a585950aee1a5c2b485671f322d2c30b826f04ee09fc2ca86130c1a18a45a58ded1e163f143c38d9b1b4a1d3c4c4897d16a20ec470081351d72155c2ca89051d9a3b8447784cb1eba3dcc13383f500f200b4032837d1d1e02fc74782a31d72155c770843700ce01bc36d83b9169a1bd441280b5092e0f2c2d140bf89a602fc46081af0bee227a05fc35f016901e64c4897d16a20fd470083b11d72155c7668ee10f0e366c6d2874f1f8a3c2c6f684cb1eba10c40e88b4b0b2a0f741098217062a10c44c4897d16a20fd470083b11d72155c7668ee10f0e366c6d2874f1f8a23bc78585771bda132c7ae8a0900f21434284853101f2107203cc47900f2124405f816105f6119c26a84fe82c30dec0b041d189a6019c1dc86a702c33a3c05ace7b1b822d346d5866f1b721d6c6e6831b1bc61da46fc80b506ce0e3209aceb916a2155c7668ee109963d747b985350b6a0c2421082f90bee0ccc5a68dab1b8236e43378dcd0eb6378c18d8df906ce0e3439881351d1e02d41ac83b900ce134a05ace7b1d0e197474d87751d621474762877b1db21c0c77680b4826b1a9c1b880690de901e67008ded169a19bc3c38d9b1b4a36ac6dc8dc11b9a378c6fc83670e9e1d6c18d838d0e6233045a883b11d72155c7668ee11f8a23bc5a582191ae6132c5a38cd911ba1d0c6bd8d8f1b4636d46e48ddf1bea19843228e8900f237046d58d9b169608646b98cc1168e336446e87431af6363c6d18db51b922d3433787871b4a36e47008b5107623ae42ab8ecd0e9e3f146f684cb1412134c03383b90d4e39ec747865d067600dc1cd8d5f03ca075409181350b0501e603c84d308de39ec7418e9d0ede14743bd87030c221e2439d84a71336140439e86411f223dfc7b4848f07423c5c7818eed1db2081c76240799b56366c3a18d7b1b1e368c6da8dc9169a19bc21b80670a7e1b6c1dc86a7104a209c73d8e8f0796197419d80370736357c3e987d1122d01b606882a116aa0f445a58595097a1ebc2bb85690c2e1a5c2b388ef09fa074413b826f00da2d541e88b4b0b2a12f43d785770ad2074413b84fd01a20a8430b86970ace23bc57f86d3092e01e40c78b4d03c602fa03ccb5507a22d2c2ca84bd0f5e15dc34b856711de15a4369849703a209dc57f862909fa184c306861708d202940a78161087a2d32036c29300da0f445aa8b4b0b2a12f43d785770ad209dc1498b4704de13f430b8079168e2d545a585950aee063c5a681e3144e09aa03ccad90b0e289c135406d93ea2824036807903c62d3203ccb471696099c3de804100f2160a036ca0913fe01b203cc047024501b65a88b470eba025401d812500f201b426942938c562d2a135c4970c52288413341e38a6a2b4c2ec40bf9696165431488ef04ce01c4125802d014a053c03c86f500db02fc036826083a30f443d78b55097a2d2c27e85950aee15a4309860d0c2e1a5c2b388ef05261e1c6cd8da51b5636e45a68ebb0e9e2d545a585950aee15a430b8fc50d2e159c4778f0b043237b46b984cb1eba3dcc7cc8cc10e360a6c14b826b03c607447018b471abe0b844d4858315fe368c6e08ced1b6a138c3378dcd0c52018c0a0865f1b921d6c747839b1bf21d8c6ef803706ce37d4384838d0cc21c9c39886450c863a247428e9b040e3a5c3b78ec514661ddc7618edb04963b8477687a71e2e0e842478f691efe3e44320873d128210bc3bd83a311ce3d6c7b648e78f161cfc4ce471b833a2d2a149c29316aa12f427e829703390a4e5a38aff033a0a4c5a686d3087b2d2c15d85950c5223bc2bb84970496250421e80a5017e1c6c0a7443d892e2d2c15d86291282029421e814f05fa058c29884fa8e3701e437a44fd96aa16542bb86970ace23bc16c80cd168d0b6638d88e684970c8c5f7844481a32d541e88b4b0b2a12f43d785770d2e159c47782650452000412580d105b213f457f8b47126a1ebc5aa84bd169616542bb86970ace23bc2b48aff168e1bb450482d90c26183413b826f14f62b645138acc926b0a5c0ce44fd87a21ebc5aa84bd169616542bb86970452099400082d9049603442b486130c1a185c2b382bb0c5224d45a3829713822b3424b84fd0316063c5a68af90046250227ec7af07a22d5425e8b4b0b2a15dc34b85670ad21834309822904ca000412580d105b20aec3148935168e27045668497052e185c27e8211042e084c2c3826715f2)))) (q (q (ReplayFast.packedGroup 6 0x20944244b8383161ae25c0c1910a7d2dfe0d086b8933f29c439f899e94ff17dc53f4b7d8b2a2d525bdcd9b16ae18e401b88a707112de62f085f104251c6638c864496ef238c42a4b7595e62b825b8c58503d52dbe4c0897d07d52db65728c1314f503d61878416814f03d4053826680a7011c029858296d726444024b6989d613bc1f24a7992fa20da149c2931d1d29c67eb85f91fb1197e6e7865e843b29e45388ae68437086c10e81328f8f17540b087c7182a2b921ddc3c117b60eea0ffc53f03fe1b723dfc18b0f7d2d9e0b5814a96cb014c1334b399dfe2ce25b1ca9f1efd23ae47588ed04c91c9e3938642811702b41d7808a96bb1cd413f441d88362e2420e436d8c360db25adc18f03dd0d5e5ab8ced12f60d5a5accb55096e18543ec436d81ce242a05fcb5706da02fa5abccc101d2330a5a9c5f31d351bbe2ae86ee93a70984056841286db0db40a089d319d92d3e37489ba873b05a41ce84ac968b2d2401d81ea88cb02c42324b4184ce0be421a4b23968e05645914a85950a0fd45a082669687109405286f49683179419942d981ce0b6259fc6451bbe37d259ec3ab04c1024e049826696770eb45994b3988ce3d9220ac41508252cde2e08b32882b2f1420a4b3591e6119a599c3f5131e10640528266928319c44a04b31831613da0d6c1ad0df919164e286448c8727143214367938a0d9a3b1c9c50ec50c6e4e2831a866b271419a4b2f89160ea405786f5061a0fd2596cb1715bd2cae5a88af50ba10bd65a8826707ea0bd41f54b298e1a281c4fb4303886e14ea174c3ab06060ba2593c419082e125c189894e92db2d34367896c8ba70adc14345cf8b9e174c10949cf8c2e273a592c0af02492c8e5a38041025126061d8898116a12a364c48a8c96432d542578b1f8aee159a58dc1af0a5d2c3e2f585f915cd2c362bc857704a62c2e3418b48960f08a4150830a960b2d1c50986830da12c0e1a38aff8b3615aa57dc3a907620caa206c97d08192be6031887095ef262456f48cf9bc6197c33788ce95df2d3430586ea94a3018c167455b8516156c5284aed8796183c340884095b32bcc5a644bd897a2d524e7c9cf171a242a56bcd850fda361a4b2cea312ca3a92569c9ff11c627d20c8c19116992b465a686c70a7d2b360bf817d0e562982552c00504e52a5e042852c9503022427f4a7f835e2a5a2acca1f0ab121763cf82dc8e471c8c42e4a7b902e2b7a536c1610baa2b9a52ecb4b056e10c24e6cb0b1052206a4e2ce03054e3802166c2cd1ae635ea4cecebb1d720ec44c08b5093372d34579853e911f1ebc44741cb839609ca2d9c1610b662b9a390c3f508351c7622f8a80842f1c7439082648427085c1098b5e931b186c148452589160c32176c2ed0b420c445e4852492db2d3457a88790ed512fe17f84bf0d71156e2ad828a92d70b445524941847a09ca49dcb151002212440f48a385960adc40e470b8e16217a335ceff1e0219ac7708734895327142544817876225f45a84225915e205a10ec21d044a0fd242ec989144627aa3adcb550c3621723aac75b0eaa37546eb8dcd175a370209ac287051a04d243fc3b107521a8241cc9ff12fa27da3c2cb4d15e620220fdc6c503f61b42333c59914d9198641c8b4c891f0c7c24580c30ccd0e8e1d1848e8c230e8c30846458cc21912198c3311b250b361668d94891f123c3c24513891e3daa1c7c5131df63c521c6c38d11460e3c746487d871a3a222f9c38d1d0d144e28985f287433c641d040ed81d603b2153c87d169a21fc1538b4690fb2d2443e8b4c81bb2a5406e82bb051522fe01188be926b2d1c0ac80c9024d0c2e35382610d360c2a11fc297047d1f6e3ed8b4c924325f453f47c58f8a2d22474c0cb12d91b0647086c08acb15945aa48e792762d32431c86910c51eae4c687aa91bb1b1c3da438187022d5201ec341007912ce259830f0f851f665aa833f0fb1195e2f6865689fb017427e42ef867a13141774815931620523f9c99114b9187625c83ab05e61872263c4c70fe51aee35d8b50913f1e343dc82dc8fd31fa46c347058e861c12435c2cb11120ff23d1c7a3168d2186051814e906f2bd457247d3962e2b923e8c4c5098e09823c3c2e904c11dde33f891a8ed71e3429f474f92ee2c4c490474990f218ca398cb5507721c6e2ba85628e073c5c1d0462b80c200c2076c0ed04c117763c882dc8bb313e427f81910af21a2a260c2331221047e0938b8d023d12fe25f84c104c1163e02e8580891b123422b458781be038c130450d9172205a0a8c14f16f20542284c7030c2113f6065896a89c7280c4f844d5829e2dec0a944699dfe119e2f98f130a2510f64ff8664880736141248d86873f018c283437188163b821accb4707822f642fd43439112217a103cd0302ca34020f2c207065627fc0f2433b9dda21841d0429b845a0f2a149cea317863a9213fc749073d09ae2018ee0840f26041d68b5084072d7c2c7821707b907961d68b5083c7295c0a3c8e9028d07560318b4a83a321ac5a5417382be1dac5a341618bba2d3209ac2d9168d049615c814e81f31c443618ac681cb04945a340d18a6205cc0bc85e4816b370433780799b92377a036cb490d062732017c5950a522eec295402d87a21ebc7ae8b55097a0344150806d15ae2d2c2ca857713123b844be8b511d9a) (q (ReplayFast.packedGroup 6 0x30b65788c2c8e1721bc385452b835e14aa10fc61b0ad9067e10f8266802f06240cf8016989b132c7c64c4b858610c2624ca230e4a1a82483cf730996241a623cb470d9e11b2622c5790acd310e042809f14b531060d883148a5f14c42974c3f920630f645389d29877018c161873298073e643204bfd834e14aa03ccdb500f22eda481c70512062c324b2c2051805149e0d385370a4d1cce2498732900f36ac6da88071699258652386c090c32b9460a8ae09067055c43047719d1e1dd43b88ea31d4a259474d89610be620cc1b3cddf06cd05b66818d0102d6081c5fe816c95072c745414c0f8be6303a3e4c06508e91e560cd879507291c4e5a387130f9103fe07f82129847238c61146c58cfe1b122cbc59716a930e65a5859516a930de00e801b003e1ab261aceb10ef130ce393866f169930c65a6870f0cde1c9a48ac8b9122930be25b8830970312dc398495f9d1e1974397495d92ba257a4d7c33f170102d66da80b48ba31c543d743878ba226bc1d48386985b1ebc5704c2b81561bd21c3c4270de90d4e1c3835298530f4453e498d869a114c17f898c82db05b46814c278cde1c62612c3670719308e51388890fae1faa15fc725057d1fae1e587eb0d1e0f52610cb551696165260fceff0741237606688dc891b033c2464be990fa3a6a4dfc36306be196a41ec9bf107920865f488208fbb1f7c3ee8264983b2bc45ce4c1b8af2247260cc8490dd5201e38387da865f24cc19782a7086e196a1cac849100d0dae1b58394982f02d45db47c9968e284c33c87c885af2d3443482d691bb0a5c46e4c1182820e6a607ce9b18173ac45934c0981521ad25d9cf671ef63e4c32084c906d60e54280862709963e325d0c3ad026610625ceca3d14f92e4e50f8ad28f032e343c04b919dde3c0a5c7c0570bc91e1e27e87868f3702bc0a844bf8a263dfc2658f910f362eca00bc017002612fa3b1c17d17390e363b1838c86370c6c1c647698ec61da2253c31b0ed10e1e253838686d7129c1b54779971e1de25c6cb8f1db52c9e5c78ed886630cc45c942cd859a2e4a1b3cdfb06cd2c366c88b9086b30d645a345d9946a176216cc8e305b12c0e5458b2692eb2e845a847a992ea1ea2538ca71168d29065c68b4691cb15d458648bf96062d52396c7170e5a2d1a2eec021117d0e960c3819507490aa615382a8877729042ee42eb87762d1a174c2eb05d122ee47288ba93e727cc5a5457194821e7c2b844b3875612ca0c9c191032519ae33588f2814f01ec053454b8a92152c1db4c0593fe26da541c79f0dd22a0a601c3b702992ff62a5854904cd2fe66ef87188f931f245a34bf78f3e206a5fac7110e2a09925b9c1bb04c900de01b8706885f1904313842e8487090c5b0459d8b3a0e820f8cb2307e907be0f88b7303dd0b861708b9097e70edc0a84bf1953e1e0a5f7c49702591f6e3378dde87670ecc11e87da97db2d2414b85b50d592f1e681816b1a012e760c18bc6946b13fc5ce84f893f327e450d89f48827104c51a8313054a0f2c4a548dd85760a4208ac11509f105be37188dc82db34040b6816e97cb05842ea8b8697c71f5c400827297c32f9c16946dd8ab60a9c36e494980ca2522310c849103d15460488aa08a9f3e1c7c485530aa2153c31040d7851a0ff406b82fe97bb0b0c0a44bdb80ce04825cac5131efd0cb6032832c838b07143684a3394662e525ecce9717a12f5e10981f297ab0ea409986f496e32d240248b7082ef05dc0684bd39bf20d9a4e9cd8f17210c7e18f89d297a33ab45ca4bcf85860c9a5e6c9ff152a0caa322cddf0c892f26025804912292f1e388896a973f284c5cf46459d2e37d43228e82978b00dc6db4693806e1c22280c6930a012f0e7428e96977f3ab45ca8ed497432bc45d04bb9800a18925dbcdf50c891e0677687810f4e14243818789153e3dfc7c88bb38c82267a0b7c16f16bd1b5e057869c81db03b414846438dae190a5cfc3cb173d2ec633f8916938b1e847c6466b9dae3ba433589c51dfd17763cf85dc819702940a8403d80ba032c01e4217842e099434882e6975f1e4c3754733815e2a42397c72f0e6522de45b8a588c5f2d34580862e975b37544158dd68fb71f6c1394b81877e11843fe44fb89fe13ec0b08b809753039c42d48d191a22d32517ca11059d234658087970a7d07160e283c085af1b3c58082d69163280c36847a991621ea2217c4c90d262342215c42f04ce3bd42158ef68c7b28bc31e4ba38b5e27da5d0c8b90ba12e7e420867f0c1d2e6e15182729733284c4c2435986b217ec34281ea97172e2c1394335866a1cca5abc19103e129c638a86790da1272e4a58bdf129d27162ab8eca92bf209c412886d12be09ca468c4a70a02234239ec73d0a010c665388318934729c44d1499d9b362d5c4e5478394e21e0a399c99d0e651de64ce87788a3b267428e40d396ae034a1b7c99d16ae366c4e2836e866b2d5c6cd83348e1f2d5c6cd870e8c7f2d5c6cd863e8c732d5c31c46d796ae366c36b438996ae366c1c4414196ae050201bcd9b006d18ee6cd8b570c751d466cd87508017366c0058da71b7d1ce64ce8d9b16ae271439c44a794e2129a280ca710a012e564ce8ec29727366c6d24b919b36368a5c7c99d1d892e3650986850da12e2e46187eb17be252a5c4c69112892e1e1d981fe9093) (ReplayFast.packedGroup 6 0x11c15081a9015212ec0c287bf032206245a482c301860694292825881872d2c5a380c31496165212cc9df018610dc23641a5944e22ec66a40c393be26540b08ca2815302bc1618b4d0352337412c882b097606140c886eb10ce1efc5a44047869e0d341a38b4b08921144226845311de1ec414c80ad0d6a10dc66d815101520b0c0398065008e0ecc4a3830116a22d3457a86bb19ba030c39589e3034a1e644d989b5046e29e45b28656834b0c7c247841906260a944e88cde81872d2c1618839180a189c24780c313a2069420982590b2e024a1d9c0ad0d6a2d2c21b8cdb168e281c38b83b3169602b435a843708da2d1c38b81510152011c5a6886901361a146708a1f169215dc5ad86f499c32d1c5038b4913ee26242bb8b5b0de90ece5a8897d07662d3232bc5e50cad337e1e5894c99bb17e42f78a7887672d445a3843710d22bd40e283b299b7289c392883916a2251c2368b490aee1fc2046cb4702ae02340724cd584522ca2669c973180914960578524970f07145c34cd18aea159a2d2cb5515c212f42d24ccf98262b7a049c20b1982024a5b9c69b1059088e1118b72999b1fb43004ccb85f228d2664caf315cd19c621b80950bca13ea314cb4d15e6239a0bbc6711699016e02d83dc82e32d2c15d862881a303440bb81710bc9077e17e891883b72d243c6806c827f06ac130413d80961a2a09dc1df03b6048209cc157027604fc09e81390de5331e0ab87a2998b0bf444c4cc396a2117c04883e48ce31b24338461f95ce187c0b08b4098c30bcc27c447788ee082c02d8c609983082c026831484bf0edc12f8a10825b1c94513812c997f10941f44cbd81222a8a3a4c9890fa6304c4eb43eb87d610dc3a48b4c95c72bcc5714c7995e231e265dc2ff0b0e216a267cb55099e158265ccb550aea12dc2b14cb7969a1e5c4338784996b10dc3194cb390da1f52317c62f169932c62bc8562930b125c24589ee92db2d345a88af5168e204c367896d0e2a1c444c245a98d4e16a254bca970a451bce10283dd0de6099a20bc313119a105a657cb1515cd319e0ae8485029d31363dc8c66860f0c1c13342f784ce0bdc21a4043968e010c0ac81228f4318ec5db4627892e287c20c45018a021e846268626995b10dc04a846c97fb099c2f28bfc995724342b3492f886e24bc5a64ca991d62152653c04b024d32964ff832a994710dc3a5853e94eb29d45a648d791ae0fd2377c6ef169932864be8b5105f231ca64fc0c904c201741674c9d8e2e281c1954c9b969616544c7862919332d2c3de8267034e296a64bc1af0586096264ac48516bd324e03289448dff0f4413282290dfd1aa64be86a89923025407246c78d4e1b1a647c211034a082a646caf30f5e2ba2377c8670c651af621b899a811328d42bb84f701120fd22a8c0970dde1af227ec0c909fa15441304c8b84521a8251dc59b163d17765798a3a84c7177412d826316bd28ee4c48a3a9913222c1ec4c6d9696166c63649ab8b2a26aa62cc8e310712b465a68b0115a21eba4b4cb4b0b36018c62c496791c62bb218bc96912ce0c5a643cb4708de1d72642c5e319092a665a88a9907cd30fe3a18b4b1ae635ec61f48cf9b6a373c4674c85852e0ff2641cb470d9e280c1e0407b80f601d41f3489d968e22740944c8187560c3c37840c7884a02940ab80c698ff15dc3e247db8c2e2b9231dc0bf0e8635ec4e98db70c761f6c5a64c7d861e131453f4c7b9f22267e320899e98f325f4570448d88be123235dc43701221aea63bcb550b2a130c34b477792b21dda613c63f184d032e0ab80ca97bb064440440a981522f720f7c1ef16912d9625e84b715c525fe676897b0c71257e2ca8098905f20bc3d647f196aa12bc2ca85688ea739ec4af422796a225fc3f8419f9b0a361c5a58227033d021e058875302910206040808714b5285e0f98a1716c931d65898af698e7205c2108a8898e30fd45444c6f8832125c4a24c6d842a016c23b4b5b96920fd43e08b5a98af0ed453d4b818aee2d5236dcb4d15e61b6a0b3cb8116a905362f2853100ae0ad40b3814c897f3dcc25f4393920e19220b7c16f06720d1c47789ff12fa27b462b8393115a24ac44c4c6b95ea30a21c9c4930e4a018c0748a9510e20a841c9496990da25a418b4c638e4a318a632cab312290e4e05586a682df31945a6816f097a10320b7cc65169a05bc4be8c5082df0e4c6328b4d0b36204c6358b4d0726219c4be8c6302de1d6c3dc8ac498d7018c15d849312fa20dc2fc8527019a01c40a68159076e0c1e2f283070a590e4e1c98717168d2e4e5a38a130d061b2a1c9c0e918ca2d342cd8a790e4a17e429385b500c6124c18883b7070a14b41ed814d02a20ad41648567014a24341c985e4872f2bc41cb454391c630121cbc7af15c10e461cb8390841f150c2a48a10810b021427c80870102083a540ca8109ed027e4b98b92810b027c042820e98d30f4442e4c6794920b72632c6170b3615aa620c2cb1881318e444885e80a30144107470b91121c2a60ec97d18392c6628e877a86d30b241b4463d963218f2630c1a504cd317e3de820e8d8f23a4130462f8d8e18ba62ec7fb038d316e366839498b30b0c3514c5791de27fc4fa41cb84a6072a286ca130a1930663c98c1898ab0a8c2f24c538f3e227a628caf510c1313e50986830955))) (q (q (ReplayFast.packedGroup 6 0x287c5aa8b47019a23b4589827b036e06d437083cb13ea23f412e83fd15be29aa0dac445119a287c4c48b1313762d2c15d8abf0b2e03344ff8b51084e06d45348adf15d2185c1d683c902c215ac54480bb197506d650288cd1626262440d81b50f59085e2ac88ff05cd06864c48a1f00d22d540c280d501ba2d1c47688cd162605f40bf81a114c227d40dc81b7140a27ec4a8894512b2254c47e8b4b057608dc0318245042e0f6412080cd0926021a120c81b10922d3210bc2bb00c6091410b8b47119a033415d80631626262462083dd036a1eb4147895707961eb43f3837f04821f843c98b4c86ff2d8454d86b70f262d32147cb490b6e28a440d84bd010e0dec292425d854e0a5c11642458362074210bc95312b224ec5a641b592ae287c37081b504ba206a0dac6e1095226ea0d0c06911da06f4191418596aa03544c4806901ba2d1c0da8185057202bc06688ed119a287c13d817d02fe27045a4867b048a184c147872314c227d41538295037206f44ff8951128a2d444ad88fd09aa1a2c0ae815903221ccc100838306fe0df425d86b90ace068448683f5076e152410b4245931201a406e8b4701aa03340da890b1695085e17c83328403251c1854185836a035415c898900d203745a380cd11da287c13d817d02fe2d2c5aa89a50ba627043098b490e4629844fa867b037206f44ff8b51053a0a541538b551696165c15c80af019a233450f818518762d2a0c2c94d11fa1a2c0c8894718ce1a6c0c28261035e17dc187852e836b262403488ed162609ec0be817f118208cc5a68b5514c22aec53c81b916a229ac4668a1f0c3a251206eca070e2a1562061c4670aae3bfa034c0d51312287c0348b550c3623b44668b1304f606040bf89f701d21c540dc81bd036e2d1c0da8597157a2afc5a5829f10b603745a48b4d054e0b1445f856b129a0d344aa895912a6069417f8adf0c0612f45348569127615e406141b5943e26244fb80e9119a25140da84bd0eb62d2a0dac3470c362c4c4c48b4b10b6048440640c3848a1802034cb5513fe2d445038b4701aa01a406a861b140e2d1c06d89ff11da09ec0da834708920d342268b4b0186019434888710a0e0aec14583ff020a2752061ca07168e036c30d81a513fe281450488cd143e2c4c4c48945157e030c37082bb13760a3410082ff103629a456f40c392a6256406d8b1304e61eb4152879d103e206c2ad82cb01621ba4455830d018506d650f861b13fe2d444ed8a0913c501a65a58a1f119a036c034861b11da2c4c4c48487129e165c464843f10b604862e38ade80d3186c4768347089225344a780650d222d2c2cb887110b60aec034892481ab23b44668a1f13122b3439589bd19a628245038a0516a22d1c22a80d5024212f45aa8217019e277456689890e5626f45038b47019e2d544768cd316a2282450f827b11fe012c33d81b516920f541a389d116952776173868d1696186c3ad82bb059e27745a582bb0c362d4458989890b2e2324102844d076e08843ff49dd929e278c4a98957019e233450f8b131312112443880b1015e2d344dd860b19120b4c3ea89dd04e5278e43f87b693bb220c254421782422d5425e88ed0e5626244de8455159a233450f818102fa05fc45d82170d222d2447f83d512a22e041a385970acd04864c48b1311da1cac66989bd14122d445368acd18ae1ffc56f8455143e06040be817f0242281c5a388ed11fe06d45aa89e307a9048610b872b11da334c4c489bd140e11545a5827b16262b7c5a38b51159a03545368c57024202440678a0913ba0fb4179826105760b3c00b83b682431cac4de8a07168e033c50488ed19a606040be817f13aa28c45a3804b0cf6048414b8b489463085c4ee49e38c2a0d1c24649dd96960aec24583ff152111564c4872b11da233450f8b13030205f43fd81bb16962d245aa823708aa12f425b8ade88ab15dc32c40d591da1cac03287f5169226244de8a07168e334c5a88a09159a287c13d82e711fe012c5aa83d5068e2d2c4e880d508aa2dca4e8cb47052e0484048869b0cad1fd63dd87f4936b0f4447185aa936727ac36989f501d2282436c49ab84ce179466549a7836206bc40c42d7877232e2168c2d705a126365a487fb0d15260e5aa834913b925865aa8595098615a2474c16f169112361da848c8d4b2d445a38717140621a43678b870d49239e20e841b016222242214009957e002244bca2718b120ee2bb85c08db32d1c1db8c9104cd002651880088d7f2d2c2ca89a683df2d240c7821103dd14ee35f86d90a75171630b85c486630cc46c282cd05be357c6ae8ba51b0d11de23b8b4a8c77309c5a6432f91ce0cba09cc34f131904c6098813887130e2431d482f82fe31a2410c97d18e51e861c487a0839f073c5a4479583661e523a5c74b1969097612e882e8f3326ac5aa46bb98962d2a32bca3b16a9189e6478b4a8a8716545904525963e2d52291c9730a85005e0078016818f0254063448f9326225a228cc7f16911066410881e810f0b2c0434413930625821e0c34911d10ece00f801b033d0d660128021033d011e0238b54863f264c41d430187820a9c1ac40c1817a030429142599eba2fc2023cb4b08a2114c1a6834f008e0696460890a808f0d3c1a680471181030e0b08994815317dc2da404796961104226845311de) (ReplayFast.packedGroup 6 0x27c62f58b3a873702fc1cd49e382260b3a4d5c8250c1626aa4efcb550afa159a4eec3b705c60c242d849d182ae02940aa49bd879626ae5d888b48eef2a0c5644733804a007c6388b508cff1ddc4ac867f0e6512a66f684a9176d26966bd89d292a32d440998a88928f011c3fe45bd8bf2205c2de8b6c92473304491820a898312c426048b191622d1a279cb470bfe13ca4a2c141017e24ee676850519b115965aa861b0ac924e6162847e8ebb048c3ae8a16925b2a54191470b9b9a378a352ce8f0cba2f620b8c1711931120e241841f083919ce3fd870a8a4b28244f88033132619ca28acad70a49037628a80dc89c725f427142d196a22d345a382d10d4917be2fc85ef15cd21be4378b4d0f2e1b0c29f41f58d1e07d23e9c7d3169107560ea8244924b2d2c0318b4b0356168418a492196921a0c357490380ca165c18a48ff93de30344f648fd8362227a476cb4d16a225f457a86a489732d441fa8a98828f051c5aa84b90976161a46bcb4b07ea330402b8599043608321d2ca47118e0e9242ec6c905d521462cb856890972d243fd8ab30f2e01b21b0c05716cd0a1603286a2828f03a41428147019a039c5aa83610aee1fc45a5436186c21fc45a54361968e0d842bc8035169920d603289f2808b2d2c10a81f3008a160a3fbc5d507891f8610388d91772067a300c5d5075a180238dc5750b3615b2300c5ef0b95076e5a883a90ffd051e073814683972d243dc81da81ab0f4406a4147828e03345a34147969a0a1438d8927196203a40668035940e2d243418867155211b40fd86c3006a281c5a4868310ce26343fd87930f1a18040a381ca8913238c24447d38d061a2a38cc99d1b561c2405f8903100e2d345d687188ed71dac5a641eb94822c140f5471b8e362d520c4c18916fd15065a688670c5d14f63818467097f0e8c25f42e385c614f42a08a108f8b2c3c59947ad96a217544ca41ed96a2025465f404184ce1ef402081ec8e672ffc48b47238f2e2632148c2bb019a0a7414847018c2e258235ccb5102c20bec45446b7895e1a5a35acf7f0f1631ea34fcbfb0d5d1a365a5805d0d7519ce4b8814713dd18c62e082e700461b62301c0cf01d227aa1e2c5eb078900fe1a0803e8bcf06ac23145df968e204c43c86cf17d62e4a2d9ca3d16e9042e0be81470fe903c65aa86a7101903be07880ef07c9040e0858103115115663eb880105aa2e2a2a5cc2311122002297cb550d4e157a292c8d91736067a28cc2ff0b9513564c480d4898b152c50844a9846602d65a68dab0169115614e86308893024c0d38266887f289c4718b28885b2d4422f89de885315e42cb8568880b0be429a84fa87ff1ebc5ba43cf81122d2a1d8c5eb075a263a1cbc3ad15c10276047809d0d6906f61a7834d037a1ec2173c5c1135509460b085d50fa5022604485770fe1085e2578595120a16d45fe83b703ef015c16741bd835606f2044c1f712fa186c38b8b470e4a09f404484af0b2a03a4482821703ee25f430b8089095e16d42fc88371699085e1db82cf00ae099c510849715a507de0fb8717168e1c943958729050609f413a8089095e15dc2ca884b01d221445a88b4d164617041288a37102e26241508cbd042e008c650853505f216d40d0816108f213ec2fc89a717ba1542128c089095e07dc2bb827501d21c5c392854311de17045918b4703e209443d980cb1682099c1e7837e84a31b6401185b507062d0210bcb51076e099c64f80c705ce085c41585f902c216cc1288604870717e4110437f84420c2441a41f78e561ca430b82370f5e2d445a681f716e9087e19f821e86a323bc2d3430f8af231da173c157084a320464f41f783ee0224074885304ea09f414187250e561c5c4c48a37102e1ebc5a38cbd05ce2b6458742e785422d1c2ca898f061e0a8417381b10e022d32187c4fd098a0c3c6408a9703e10b9e2ca80c104c2327c02e815718bd0b7624a8698851f15f41dc893884bb15dc3f8425782ae327a121c58b0b322d7a120c6a706a107d64ac83d48113090404441b791ae0fa2044c1b716a20eb40fa8b150c2e03a442987290e561c5c5a388dd052e2d342dc85c71646090c17f8257146e099453188c7074a022212bc29710a6217462981910aee2d12121c717168e000410b83bb152909060fa8b1512422d320faca49148e2a520dec2610d362e0a0dbcb4d0aee1ca439583d1036e1c5c5a388dd10a2214c20684a1168e0a5c5a8898104522c545738a6d19421e7c0de418f8422063c0fa421796a20eac1798217080a2a22044c0891511085e17985e6837b2d4416e842903221fdc3e28b450d5a207c46080c705e601ea0dbc5770e521cac38b8725050609f413a80e910a62d1c1e884a112fa2d445918b4d16a208a40de82110f3e06da0dec3f504520a845a883b1197a06f46508a89076e085a11bc97d072d085e1798c9e837b058465741b785ba10a45ab41b596960b0c02e869e834312bc2ef41858ce61a3417340dd8a320c5206acb1315bd01a64768a1f131206040bf806901ba2d1c066818516aa068406a81b512e206e41ea844516960aec0318245157e2af44668a1f1626262450289fb09262be405889bb103610b412b8242836b01a4476832281ab01a447680d5037a0c8a06ac1a1125a01a44768989042e06144c4806901ba068406a8b4b0576)) (q (ReplayFast.packedGroup 6 0x7424dbc17d11d62e224d7cb49156619ec1d349ab892e287c4f8432580c60c924aec95d109126764b085610af2182c4cdc8b913fe24721eec3dd1695004e009852184360f7610583dd034e015c1fa40139696320437882610a42004a4c5ca1f131626ea4c0ca1f131627aa4bac683140e245a4a3c49709161a824a2cdc906cd24462fc85ed15c5243e5cc8b5080d701ac5ed414182822c346b98c10921b1c145e28b291ab90bd63a882f49203209c4d540d38c7e034a474ceb3164d235e7598b8c8ef33acc3bc487d9d622e323b7c87d0edd227643e8e9c8be717cc3b748478be63a72198c3311b7120de1988dba80170cc400542cd859a36e2417c2cd1b7520b6166800a8e0f26743834709933a1c22382c99d1b6d02fe05f87048e8702fc3a1414182821c12331cab30cc508d65e082348a4b117c2924035806a2d1a224c4491695201e00688368e372aa45aa4045808a2d2231dc3390e350b5e16b8b548b5316a45aa4389871218ea081c57502051ea63d48b54890f0d1c24340ed847603b23fbcabb16951ed64c489808d6f1adc5aa4791985e2d5238fcaff16a914ee38f853a8e470ea44a347018e022d5235ccaf50d711c2e1d687f685bb331c5a342c185820b72343cafd0d0d042e0bf810a8dfb0ebc65e411f823e2d1a012c025169517ee2fd8b468d3f1b8c3da4121897a04822a1c54316a91a7650a84970f35198e3cb87cb11722c0452c45e991c626da092c615135d02d65aa80b50c361f6425740b5824a2d5425b8b55169617a409284bd081a2d444a280b48bd300f45aa869b024902d66b98331187e36ec2f4808b0bde02d461243a79692219c391430d947a32ba092cb4b16aa16545aa85751ae60cc42b385610702251461f85e9024a35cc1988945187e36ec6d588ce824b0e346128bd31bda28e405a827504fa0a0c4a28c3f06c623bc6b98b4b024a1c942518b57144e12245a88901074e168c14283b8824b23bc676897b100e2dec66c871714ae2a9c503881716a2261448780af07720c340c4812485eb1d54531831a824b02bc5a8846f057203345038afb130a20cc092810705e918fe0a0874285db06bc17645ef9b8219bc385412b82ae0254095418383061ee43c6882e8bd3002c6dd8754831f16140c745dd99da25ec06945cf8d3e2d222e1cbe10ab115460d586fc8a9b2d343678a748a6f17ac10b402b96aa1734015433b8c7e30ca12ccf5d0efa142419d82588a03281c38b88fe899b11fc5b08abd129d08d611a891089570edc16743fb96a231940ec897487bf165c3d443cf905a23a2008c01116a90eee1038bc70cc6189215acf5d1eca242432084c90a020d4a018c03116a106d60f783b68023004438b8b46820715e42bb8b0b0955021642883de80631084549402b848624342b4401380ba0c52008cb4b00260044007800d0e521cac1e887170e4a2d3454d8b51075a185c074805d036a12dc54b83cf18a62a5451b802b0ae615bc1d287331512108c20f80310aaa0ad464f8085076d00c602e8011001e0034018855f02060eec121402b96a20eb425b8617074a15a42b1873315122a042cc858b00560edc211841f11390f3e5a483ce87bf2a1c29c84fe856b0ad4164895087770ad464f41b580ba1ca439583d10e4a2d345a883ad162a03a42ee8c8d15e6154451b89e50bde02bc34e82c30a9a15c41dd8791090a125445e8b49108e18140da860b16ce0fd458185cf07bd004e1fd80130e4a1ca439583d1169a2a6c58a80e918a62a5451b8c8d07a229f40b0800104c2133430b83a502290fee5a48b4b0aee1c0208acb4b16a20eb43998a890846107c08a85cb00fa01fc27b84f90ae614dc46b83f3856a0b24486411587e617a41fd815102b60edc4868a80802b107c5a5816100fa01fc27b85c30ae614dc46b82b505920452009ca9b16a2004c00a8772909b246448b82fd14a5154639587170e521c945a685dd191a2bcc51b879f07761e44423884d133620242a8881895371ca45a6872b1535251e22f894696cf2d441fa8a93076d2d960318bce96b711fc2d7894e912f1c9444b4b578e4a225a08acbcb022a24325a7cb51075a31c2595cee111e528fe1df83c48f5315dc34b4781886e02445958b4c8d8319747478e7b0be63a6c75887791dc23a0c74b8bd10f01093e51f87a9049e1b02366cb4d0d9a23425a2cb470d0607ea59dc8890fad2ca610c8b4a9583185c56046b78b2a1ada52acb4b0426296a027c04f14a92c860748717050d27864be89e0963f185c26185ca81db0054009861901d92c1658e8b4e8d672acc42b469f8d3e1aca56cc33f0c2a15b2564c313118e29fa55dc06309a100960128021003a165464c4aa98d3620c254dc97d18d52a662068c1514f12a5e0b085d507a232ba259c34d0965258e46081ad04c1121e30d84868bf7258c2fd498d969206040be8ab30cf626322b2cb55067e1592446c48b029d174638885d083a32d2c03181d0877b2d3443c83bc906f230460446b592ee20da31ecabf111a18f2315ca9f0d6901660ac805902a900ee13086a7007618aa541c2290941285e30d829e930326044be8a170839298e4678bd2948336ac4674a3b96960f7415d4a318a6a14dc1db848b059e28845c74a0d944e2832514ca070b1114ee4c9853a942f10845a84773875a098417f8cbc8edf1dbc3b982931d35) (ReplayFast.packedGroup 6 0x1b420f7cb490aee07ba0f2c595034106f657288610bf2085a0cac207033d064e4778a09088227b20c3c5ef1b5a233a0c0ce83108d05ce25b863a822b0aec52840eb875a171200acb4702e61b24365400f81d617540078b4b168e2d44456897d0b720efc30b87f109d2131c00a8aa313fe1e02075cb4b0c2e28fc11d8617147e005411c401989162fca00ac7b10b4d003e0c08187032a05842ea85ad121d00362bc87f08003104c5a88ac10c2e005425b88e1001a231c00c89cb08522d6400780eb0c2e00542098b51076a12dc2ea800111c2003446380191396064c2e585f9148e036c5138085169a253440087d70d1e08ac13940eb92ea2d1a00cc00f002a00345a6841316a22b044ab895512a625642098b510baa0ed40c08187032a2c543058be311222f9c44382d30c960f2c17884370d922d1c22f83e505fa1bfa007c01508262d441da88e1001a006425b8b4b118e185c0008b49001e04545a4800f096e15dc30b85631692000407582ff0379045608a82ff15b612dc1ef89cb12b2185c30080850ab22d3208ac41316a2175400083a5146a0bfc2e5850a801f12dc2bb8617069e158a006cb4b0c2e0fcc5a58617001a15dc4b0400d96961654154801503ca2c542098b510baa0ed425b861700020454006800f05d90456156811500222d1c3f8855f0d0612042bc8235076208b42bf884e87e72d242bb8960822b00040f28015003226441d2841316a217541da8cc304c22d442ea84b70c2e04521d8c68311c2281c01ccb4500710ab617f885a85532d6400a41e5802a039a0f1ca070bd1066674286468327185c2e382ff069e2322059c0910f6102161658889050d006646387f2802b005420985d516a100565a58595098606040c381950dfe0bf41148a47118e185c00084130fba2d4400c8011185232a40f181e50656298431b8b4714a60ec424b8a8901221c2c211841f002a0324130805d12ca0fcc3f8401996a22c5417e8617075a1c2c00c8505144e2d1c5448427160a0f8414e80128033185c5a8870b047217ac26183ad0a32165404282bb170a017407180a5062a141c102828b0a22014c4b784f9146a0fd400c83e6810b0aec2ca84c30c2e32ec2c3805d0b1e0a1c14580b3062a08142e4896f0362144404284f9146a15cc0c982a903320ab21fdc1ab070f0ebc59e41d9889e2bc44f489e713b603a457084bd0ba229145218b55168e186c245846113ce2bc45708a4514862d5454a861b08ee17445a389e913b603a419f84bb1172122c5a38af118ca0fec02581d900aa0e1c241828a89772d2450b8b4a88c31ff4658897908c224540ec8688890704dc094444f889a113c57889e7077e2b8425e8b550abe16545a54477962e279c572443d897a15842ca8b5487c3033446541f796aa186c25b81f6879f17d416043778b2a2c6a1b9c8af0f550c9e40e8c4110350bb630a84f4852715f456c42859dc219aa100cc35015a1de20c6cc110d2505be60588e9015b0a4c74b406185da05bc30b806116a225f46288b4c80c301840a38b6516950186030859b169501860b782831216051c030827d015a06343928a270d41063640b818d09761a6c10083270df5063640b83730e4a0a84114818d050a042a1b9c30b04021bec193c437011e11b45a48b4b0f7a11da0c6cb490f7e2d2a056cb4b12160dcc485814702de184c306828300c22d341828ab904ea205c241818d09761a6c10080ad0df62d1c1f0843710d211b404d8b490d0a2f5a0c6c90b060a05bc30b87b5092e205c0a3828300c22d3419382ed1532108417c872506962c2c4f78b47141208040188b6f0f9a05840c643738e4a289c350418d886e0632193c90b02de01843928283028e15d42bb8bcb0af200d41008b4b0f9a13a46508b7680c32d34485872500c2289c350406185da05bc30e827d064e09ec4c983d10452003c00681471696166c030803b062a23f45a4432789462d1a0b7c16f046208bc3538b4b0b3615aa0d4c05f064d05be5a581a916a205bc25e897d028e2d941e78725087905be0d48b51169a10345a5816f0f222d220d4c14703521c945b28b4a8353051c0d48b65169506a60a381a9075e022c37d8437011e2d1c4858a0708da2d246368b4b0b360adc38f862711de19941338b0b060a125c3da41a983521a9c5a5859b0ad506a6176890b169a2b0454c82a1001e12ec0c4871b1696166c15b87cd03521a8c660806507ea238c0858b0715861f1c38e856b06ee0dcc2dd84db09da0ccc4548cad04cd1c6e007871b16912b0e5a3871708da281c3618ac2921707f45a54289854e219c14443cf879e242a176c5f705da2d2a585c70d140e27ba560c23315810ce6257859306723342581c71701d228845a34aff812a22a22b6c617096e15b2026c9a9009a297257ec81d1882206a3e9cb4915661f4a27acb550f62169a0fbcb550f62249a0e9c15903ed03ce3de81d305f203cc27a48bf897a195a0fecb550c3622fa0fcc1f903fa206a05fc0bf161a35cc1cd4abb81ce0aec1434a9b95362d32554c037153719bc59f48b784e61f2c45b4a938d023332543cb4b00c60aec1024a7d93a6229c0a04a75943a27ec4fb447b8c9611ec5734a638d26229c3844a3996a20ea44ca48a19566228219dcdab0675004e1d685eb0b2a0aec16082390476004a4f2cb4b0436296a0e8cb4b0576))))) (q (q (q (ReplayFast.packedGroup 6 0x21c4098858083c33b845a885571d9a33643a1882d1b8219bc3ac8b470bba04fc41785ef0ed21dd428e877b16aa16547cc821912f633b46b9897f178a37241b38b5318163bb4781853d16562f4474b8e8314762fe43878d5f03c21fc2046c09716aa16543a48af3168e0124237843d007a194c1778b0f051e0e1c0648067011a263c49a8c9883d32d1c46e41e7962a01ca0dfc97d18f21bdc5228bcc83772c0443387970a82202422e413f987a02fa035c1e103d2079c104806b027d06de552819e812f06fc0dd809716921e5c4338b550b2a06dc2d388ef16aa16542618b01133a18120dbc86717be22240328b51075a1c945a385b90e960c843dc827904e20a042928205036d06fe5aa857712c105be04a826281db2d5411c8271057603b417640fd82de0b5a04bc4810f2e219c0dd81bf0906025c2418b47090212ec0dd40979566263407e832d0d2a157404b412f8ae20c9a04bc5eb16aa165426188e315662d441d68867168e2bcc2dc874b0dde32dc4998097116a1acc394899314122a3c02582bb128e0f7432d856906d204bc10d44bb96a211bc2dc874b05f622a2241c4810f2e219c08b88e313fe22e45778898837f12042418117037625840f481e716a20eb44718ab30f2e219c57985b90e9632dc30289330cb6182c504884d037e22d2241c8e30f2e219c4ff88b9022e2bbc44c4285850a119a240cb55169215dc4b0447996a23b342ab8b5c88ef2814343428f8d360a3a232c4f116e10a4e2ca84c3052511763ef866288b31b844138afc887718f4392877711121ba458e85e90a9628144fd8abd196506ee0dd843b13fe22e4471845d12fa2b4c4948117123906ee3858b50837306ec0dc885e86e7238c1b98459148a24b2230c729130111762bc896088b32bcc546443b88b22d243cb8867131a2acc07e8b5508761c2c58084c30b2a17ac1df8b1f044e1ebc00784e1126623dc13288b7113e06c4231445996aa165426187a8889f23dc46889331342183a21dc70b16a103661a780d8831b2d246ae88d90319108e11489ec88270aec0a382ce87f72c542ac43f3940e28a4019880287cf00dc54d43959af629f2106c065036208321a0c705114e2f12156c84905590c9e1148af317390c060008b150446207a175c54908f10ab6303827284572f4446b4211941e255448b41ff8e2e0ec20e1c527060d05be5a8846f01220f9a0b4cbe90559038674180e0829b2f143f087048297146c28f831482032f1401b40fd838606fc35740f78bca05a40a640e1913a05ba05cc9f30966038204dcb550b2a27cc3d8856a80df1e5c5798ab30f2a215c0d183948027238c44481010026026c0378b490172220c07b881716aa004c03282cb0202281c38b898500de2d2404d8b510172051c44180f713120b3c2ca8053062a081428f8b3281ef0b143418a070e2e2184575849f174502e6032886905961c5c5a48683140e26140a580f716aa2d4425785950b062414108881713222624427814710962d0c167805301720fd41338b330bca134c18482f9066617842f885d901fa04340ff4211940e1c5c4fb8a570d6e15e4494897483ff176c5af4101911204020e0c61b0fb1040604d8b5100de2d24165886900ca070414181ff0f2e2d542ba84af0b2a159c18a834102020fec10841ff80ca21a4165809b16a2051c0e0828303fd084635e8aa283ff2d542ba84af0b2a27cc2b3834102020e1c0558aa3013a10dc20286f283832d542ba87f082c7125c24586d280272224009411d823a2d220a4c33f08b61eda08bcb5509861942009cb550c2e019438b8a07130a0b2c0a382cf029202ac08b8717140e26145aa809b16a212dc1d682cb0a02295c56e8ad502c617545aa83ad12c20f142b9801282c72df402989050f89052e361846515221b4204dc06f169221a43678683013504763cb87d280df238c037411796aa27cc176406f96aa01bc2bb86b680df01bc38b8aa6820327cc1dc406f96a201bc38b8a0715f501be0378717076101be5a8806f0202117422c843b03fe08aa080c8e316aa01bc50c8b5103fe1c5c4348065059627bc3ab810103820bac24b88ff0422085408b80fd02c6052c3de80b1000a21242ca8b330bf20c9a08bc06f14321c5c4f788ff023a01bc24b81ff16a2045c115411d80de286438b89ef11fe0c0408e87f08603125c5a881ff04550bae38b89ef0eae125c165806511a6051a115c211042a2de459941018202278a0ffc2cb00ca160a0e0c1c10d8907b61fa822a80df2d545a8806507e61a14341806f03da1f040b08a070e2e21a42bb84d3127e14fc0c889fd03fe0c020f6c2cb0b0501be503871710d201bc0f687ff0f7907b603282cb0b0501ce51e8cc880df2d4421283e9086e0b2c03281ed00de01cc17587470296238c4c24163814a058c242814a83ff10dc165806503fd0fce43480f716a20fcc3e084d287e70b2c032858287db332457289930f5d026e50387170596019404d87410e8e057c06682ce83ff07043a381ff000a1ef40398147059d03de50387170596019421b809b0e8203dc0838747059d0f9e5a882fb0baa0f920a9cb4b0f82160a051c0a302ae054a1efca0908be27d21d8c98903c50e2e4be8ae8855b302c1c588e885533bb43be8f030a121c0c31542359e0a3bfc1c783a1097d08ae1f68a8907ce2d1c21b8a1910d2) (q (ReplayFast.packedGroup 6 0x15dc0a386fd03162d54306861304fa2d240228297025a00645a888e3043d062e1098b490aee187452880630d8e056c0ae81b503160bac101421391c603ec02082f905ce179430f83090f8e0ccc5358a6f102e256c4c7894b00ca052a07dc0cb058e0b72022cb55169209745a3812d11c6281c2488d5f05be335c05f882f0bde3704337882d0eb22d2410c812d168e21a413c8b550aee238c6b9839b178a37241b3838d0112281c4f78497193a205c00c8b510b8209f413a804507ea185c7e2860d0c26132c7b98f0b028e3d745a18b37009e17945dd85e105f210146d5833305b61a4c07d836517f2084c3b787f705c509e613c8b4916aa097215fc0ab064909e65a3812d16aa2d2400c8b5104ea09f4309860d0a8609c42828b4684e323bc10fcb550b2a11444348b49011215dc0a38a07193a261440b8b43009e0be4210898f061214d420285e10a3e0ccc16d80fb14a904b65a480c88033051c5aa897d025a2a6453c85f90b2a006410f88e310aa0aec10b80cb092e2b4a10fcb470e2e00d455388ef0acd00665aa8595120a16d44be814711c627fc10f82bf00320aec0528216843f311c0648b48838b15d410f412d95ea2d5430b8271025a07145aa861711b909c65a4819b11ee0e643f841eb92fa21544d68ad30022125c0658536825b07145aa88e312fa051c13882790b7e07ac09c812d135a2b4c00884971606085a0f5cb550c2e2bd40f58b49033623dc2b183998aea15e419041eb96aa185c49341c596aa185c471897d15ea2d1c43487170d9e280c5538c83038a2f9451f8b470e2e280c0e282710a9a25040c888e503d50e5e608869317f206ca0b2cced1ae6304201ac5750af215dc01a404f9692099c3de804e829f02940b2814e86ff2d44057821718ce1e6c21280950802134c238826286ef0b0c5184369895e17dc184853506ed0c764618953063906ee3178c5d03750786504845f091102e605c81e0869b39ec747865d181d0cfe2fc85eb14f10cb62cb859b0a950c864ff8966862b25ec676897f14c50bc65a883ad0baa00c41d9835905e211c43d642f191c62d441d68d8507660d6428a819f04362d3c4a98095151e3312112ce830d4901be3418869115e089409d83c7086e01ba13fc27f1389089650c845b11c2089205cc05701720822171cf990d810b1e5048984855302ac20d41b791b22b5c0db428f943a27ec4f740ad9dc21e9c0568eec83e73b843bf877b1dda155c76580e0815b21f405688d6809f013c0f941b38ede025c28e82a882d7015c0b584128337219c0cd81b318310a0602b8582812f3a3c5f4809684db0efc1e18c508493105c63740cf819e006211bc4b50bcd08d65f685f9120a2d2414b8c370bca1ab4231800503621882113c817072d082602b8053059d07e65a38b49052e30dc2378049190e16140c781f30eba2d045f683090bae176c2f88a850732084a0f4ce851d2e28ca0f0c3a909162cca0ecc1f905e106e65a883a908420dfc0ed4193914214e4257852a82b3151416382e2826f1fc425784dd0a55036e44981a0812f1974605408d80d62d5403286ba80d7025c5a3806b011a04dc06d413b96d21fc206dcb4916aa1654348879710ce2bcc032872507da318c5848b110f72036c11485a5095e0ffc47781930d2e0a6424782bf0af21ec421b89fb140a06ac41a820904da092447885ce826f0324046c06b1112025c579808d1692219c63181b90f7208a42d288ef10a904c65a8822712fa26c411b408d84ba2d52035c06b03fa01ac0468b490f2e219c49b893d12862d542d5898d0fe609942bd81b103a102360358065028e2d1c5aa83c10b42124c1cf8871015604dc34d89250a5d01ae04b808d00d61d24245809716922d543cb8867168e033c57980650b2a04c41d4898d07da17e44c78965057504c6067848b01962bcc5a8897d057606f206ccb5113c216544be8af30b4a12bc1ff834d069e1a5c14c82610356137401740c996aa165425787a880d7023404b8af31f8a01943a481e701922d447668ee10aae0ea42458b47019e117c22b8b55067e19747478cd90e8620b46e0866f0eb2177409f882f0bde39ec3b487750a3a1dec1a680d90b2a3e6410c897b19da35cc012897f178a37241b38b5318163bb40ec81e11abe1d2c035813b01ca1a5c10481590261078632e8e7b1d1e1c3c5fc8e831d2e2f4476a8ee9046a1cd43a98dab0c8507665a388dc8263145c59940c992fa31e40ec85a5097a10f45aa88ef0b2a22e441c89ff0d2e24a460d408d8262032404b81e7037e2d443a48f0b1d1e3f14032808d1cf619740f040c9812e079c3a481bf16a2155c7668ee11e163a3c66c8743168e177409f882f0bde25ec676882d1b8219bc3ac8fc503d22d246ae874b16aa1c146e48367071a3e64140803d0ca60bbc1c3826101922a82140ce7b0cba17cc5a98c0b0a3a3bb43be8f030a7a2cac5e88e970e323a0a098c09703ce1d240df8b510aae3b347708f0b1d1e33643a18b470bba04fc41785ef12f633b44168dc10cde1d645798fc500ca2d246ae88670f2e2d543828f990b2a37241b3838d1ae604c473d865d11c611dc4c6877116a6302c1f6851d1dda1df45848b111e0614f45958bd11d2e3a0c5fc82bb0e1e0c5420181b113f6286c2bd822913e904c62ca843d007a194c1778b0f070e0984064898f0156) (ReplayFast.packedGroup 6 0x21c63187b90f7608a421f8b46810f04b43f8827516aa185c0968147010200ec43382bb003216544828209010e02cc5a883f5058a238c0a888171326264408588051412222c4f789851436032c59986f50342099c2fc80b10362001440d884910da1a04237849e82a3295c07d8b4102c206f2096cb55028e020401d88670576021c2ca890500322d4410483f50aea15e42bb85730ade238c0968817132626443fd810b141226140e780cb16661bd40d082670bf202c40d880051092206a096c2bb0b2a2d444a3871d019607544f88217037a17840b08a11132a101c0a8410b9322264c3fd881716a20fd444984d3132a099c21b8161000a1dac4a081850451040e0e5812c817315bc2b985950342085c0d585e11422327a059c2bb0b2a2d4430d83a908be28c421687fd046e02ca043cb55010200ec2ca890500322d440438b550c3600d45a380810b2a241400c8b51028e00ec43382bb04120fd4162846d11c61a0c5038a57086e0fcc4f78985102e134c4458a1b16861bd459981a11682099c2f280b1081e17e40d88bb50666206c1b2849f10d9021e47187f1168e2d540a382bb041215d42bc803512ea0ea405c848b12b62eec5a18a84810300ec0c180810022080a040c0870076060c433808118c61eec1148b76810305ac04087f08143222442a8a0d16d502060438f0b1eba00645a885571dc23b340af8e8f020633643a1803b1ae635ec09f882f0bde3704337800b0eb202844bf897b19da0d046e48367071a19743ba851d0ef614247cc8c8916aa05ac4718183162a219c0a385750af215dc2b9856f069a35747768081102e264c4c88229100a1fec085867b030a220c11680650826056c0ae81d90b32090c26282b30bae176449c81de83b30aec5a88c41040a0edc00282f90e6609cc424816103b102067ae8f0b16a2155c7818703153e39ec6b987431af604fc4bf897b19da0d046e482bb03a60b1447187c70e3a193c0f680810b2907b67708fc510c20c645758f650806119c38788f317f208920eac5f10d31020615d8b51075a1eb41028c430102005c02e8c610ee5057e15d803b058a021c5aa88e30142060c58a81470b362944543832503aa1fdc0af83b701620014221881b109e222c18b88490fda1a0435881851286322a043cb55014200645a884871912238c01d8183162a219c1628087111222ec59d8c63144e152c489822907962af453a83d510da32cc37183010941021e35b8f5d00322d442ab8ee116aa0284243816b00761f64766810319b21d0c6b98d7b027e20bc2f7866f1b8233b44bd897f068237241b3834d1dda3c0c73d845f07521edc6d5831517f23a0c35288f307422a7c747865d00161d643b487750a3a1dec308848b1912238c0c181470af215540f68993132227641148805021619ec4418065122e24e46208087139907b62bb8d5d16a2117c1d487b70aaa121c3ec8e7b1ae61d0c6bd813f19da25ec4bf83411b920aec6d5831517f23a0c35288f3028e074c2458f991126155c7668f5d0f8e076c51c819f12ca310c040864300ca13e43a987f5074a1cd4132838f05323d943d88319002e3f12081c03b030604b45aa80a100322d441d4816b11c600ec0c1818b0e3a1f1c0a38a07087e0aec3db81d314721adc2aa81031886020417e84f882d700ec0c18b550c2e080c4718b550c3607e4747827d0142051c01d81ed03a600645a8827502d633643a18d731af604fc41785ef1b8219bc005875919da25fc4bd83411b920d9c1c68f0b0c2e3f1443385571d9a3d74770865d0eea14743bd8509042615d417d85950ce226fc2b342139f321d0c6bd813f19da25fc4bd83411b923c2c5a885571d9a3d7473d834d1dda3c0c3818a9f13463d9423388f30d4a3a0c5fc8dab0629080e394872b146e12820fccb55007607b413e86170142060c58a801916a2051c2cd8a51150e0c940ea83b70162001417c84431036212442781850c9a08a425087c7060622a20f6c61703062c54433888918c61eec11484a10fb61a7c37187f90fa905ae5aa861b0076060c09640a1968e00ec0c1871711c6028400c8b51075200ec0c18b4716aa238c0c587c70e2e1a0c5038ab708da10dc500843f02d61adc5a3886716a215e4081803905fa0a940f6418b8e2e264c4c88229100a004c3dd8aae825b1c5c47180a190ce281c1f984230026042a01dcb55169200ec12e40458926018c4e8403b8316132c5aa8f730c2e3f14141804503de00645a88b49052e30dc0968f0b1b8219bc6af82df105a1d6410c85571d9a051c7ae8ee10142222401d850519b207e405f8e7b105e36ac2f78db50ed237247cc836703662fe43498d73073502865aa801916a22d2402282830316154437e82031abe0b7c6768141105e17bc6e0866f105a1d646d58db51b920d9c1c6812d09963dcc30b8fc51e1608642ab8ecd1eba3b847cc8d73072d00ee2a885950c3a00ec1d786f9014202c418381a10bf2269a101c61d0d8d062e5aa804516920a5c61b81ef025a022400c8b510316222459d891304062d5458a812d03160cb40228b490aee00641a5865716aa084c40b8854842709f40f78b5116920a5c61b83f506f60de41be824511cd080e4718a27141a07841e5887f132a0f543488a9683172c545aa860d0c260a0c13e8617008a07bc00c8b5116920a5c61b83f50112))) (q (ReplayFast.packedGroup 6 0x24145798019028e238c559898d07da17e401d88530d16012c4ee81288077051c5aa80a101f6085a01ac675123100ce0048b550c2e079c2ca890515e6186c13e814700661c5c503850311c62bec24b803a80672d2455981028033002400c8b5116021c4c168401996aa00640198b470e2e00d43f84047846e139c272403380122d5430b81e70b2a2414579827d00322d1c38b8147140e238c019858913de27b44258497102e00ee50385890a0a08243e28b430c5a2ccc3d78a4d149e099c2f28bbb0cf2247c17c895b066500665aa861b107e2d542ca81c50c362d1c00488ef00322d544778595038a0024579861b168e21a41d4803b16aa186c12e403b969204742868ab300de21bc3fd401996a2143412e8b48801300243928019056e051c38b8b4703a62d5404380af008e00ec004404794fe02a42ca85f7035e2ff4482858d1066055c067849706fe25f4569403b80221ca43958b5501122d242508183146d002601d8047009e00245aa8595003206bc2fb82b71245013e5138c5916a2078443f8892801300ec5aa801900c200244718a27056e31645a88ac100f60b1445d806d003200ec023804f144e31643918b5080db2154506828f136a2644036822880f7011c5aa80190076289c62c8b5103c221fc4498b4903de15dc0208368809f013c5aa8595003206bc2fb861b008e00ec51382b718b21a8424488171412224c491404f809e00ec5aa801900c2002430d8617144e0adc16288e30d4222ec1478a0d132208a41e8806d900a1e3462683d7110a133423f847b1802299c2d18aad055e1fbc106404f808e00645aa861715322d4401d8275144e07bc0f0887f11261ab41b4404796aa006401d8b47009e238c2ca804716aa0972023cb49008e215450689910ce5013e5a38b55094600ee00c82b7028e2d54027803b16a23374471807b16aa01b4471801900762d4404382b7015e051c0278c67153208cc3558291052a006411989ad04da00aa03dc2170a5620cc1bb8bee80db00ec5a8897d16aa186c652403b96aa006404382b7015e051c0278c6703a600ec04d8b55009e00ec040806d00f5026e040809a810f16641e740818ae6176c238845480f72d5400c80611f3219745608a991d9a36ac676863f19b2177409f8db5059a290441687550e463c2c7e28557056e02bc0a38c6712f63a3c7ae8ee10b2a06bc1b4825d0fe20f3c2b08d5d0ade39ec3838769018a1dd41a6851d1dda1dec78185090e062a7c4d18f6508ce23cc3528e831ae627941c4816f033d01b600c804f00761c8c15b814703a62d5435480b316aa0064027803b0e46051c040881713262644043807b0ff61e3403686a90d3a056c0888113020e15a447a866709a502ce53f80a90b2a17dc0d78bfd079e16340ab837e8077006415b80af028e013c63381d316aa09d414186130c1a026c01d80b30172264c2ca85f706d2325c0c1844911d603ea062c66f06cd02e600c8b55009e0adc0a381d3015e319c309860d01360a0c04587c7017215bc4a385f706d2325c12f879a8173251c36b879b01720edc5408189114902e617c820f09fd02ce0278b5500320adc0a381d3015e319c309860d013600ec13a81ef11c603ec3568368813702a42fb81af17fa163404a842504c500ee5aa861b007602040c1807a80772d5400c8869050609d430d804f028e2d240f785770f7e327440b869d007606d417484fc8103281c195404f91da00645aa82b7028e026c5aa804f0b2a020204dc0a90b2a17dc482852b165e00d43f88595079e06bc2fb80af056e051c141860d192e024c03b825b164a1214298404f968e021c5aa861b009e060c03d408796aa2d2412e8019056e051c5aa8b490aee17045978595079e09d430682710a8501b62bc857700d9020600c8b55008e00d42b44047808e15aa03dc99311d6062a027cb47140e0caa01dc8ef16921efc05782b7140e28544c28aab0dae0fd420e80bd04c2201c04e8437009e0be406284fa80332d5404080190cde370477080870e4a022438b8ced1aba2d1c66c897b0c7e034c53e8165068220b44178dc90eb217bc1b3838d0196021c3928ced0c7e1c5c66c8b4712f6034c53e882f0bde3704337882d0eb200ec5aa80891aba05941a08dc906ce0e340a380190102165448282bb03a602cc78584cb1ee62d442ab8ecd1eba3b842ba8e7b0be614743bd85090f12026c1a68eed1e061c0c54f8f7f1f2202e40858817146e01ec0d8889f15ba3f147cc878280f716545a8846303ca136426b807b018d042e2658f73028e165448282bb03a602cc7858f5d16a2155c3bd85090f123bb47818703153e3dfc7c880b91f3209647e283ad135611cc3d640cb819628dc3f882a1028e165448282bb03a602cc785897b19da034c53e83411b92132c7b98b510aae3b347ae861705063f1437e8f990ace1a9c0d98bf91b56298a065c1470b2a24145a382bb03a602cc7858b511ee63b840658905008a042a065c7f119b22d1c4bd8ced01a629f41a08dc909962d442ab8ecd1eba185c7e28f9903662fe46d58a628173185c7e28f99133d026e15d81d30b2a18742498325008a075405580b8810f032c01d8867010e318c3dc87bb045202045aa8595120a00640a3894716ee0aec5a8861b0752117c5a181b904ce0edc02b809b01560552085cb4107060c1a065c03b10ce) (q (ReplayFast.packedGroup 6 0xf440448f731f323574265859506ae02340c980331b920e340af851d02a209d416e818b17f2025c0928ed50d4a3a0c73d857505f6065a0a8c63f00de20bc2f78d5d011a00cc2ca8f990ac239ec1a68150832f010c21a419386e209ac20485b5120a2fca076c009162e039457b8a1f13122d4407688cd00d203544da8729158e1b9c4c58437084e2752076c2bb16aa00244c48b5104a2287c471860308e612bc2ca80ec831737046d58a6282a33a3c32e863f00de20bc2f781110ed21dd428e8d5d011a37046e484cb1ee619bc7ae81251daa1a947418bf91b56298a0a6c61102a103f6083814c81db24140e9899481cb2d441d6800916aa03b430b800d0b2a07fc4c48b5104a2287c471860308e6219c15d885301fa03945aa80ed0022002450f898911c6180c29b40ed96aa0024471832316a226241288b51076a185c07683c4827b124c2088a9081fb133c07e4127914e2692072c157012a0a8c09380e50316012c14d40038006219c77a844b079a1e4c396813d024d01be0a088a700dd062e04a8157194e21320c4c303084e134a09fc509069a1e2443281070e062d8c09f412d967204b20c2c86502a105be07d836a82d713240b4c12f099505967b2812c82bf3a3c32e8774817302e4139412582523ba4284812502a31e24381810716c605361a98f910275050e3c48b63020e04fe7c8836b0277190407d41399dfe0e3a09bc5130f1504c62898f80825f2a7c3c5412d953e3e02094ceed0efd04967768f04823b20b43ac400b80161d62089c7510eb1044641687548217002c3aa41079f8a1cea081cfc50e7d03ee7e2873c81e7050c47d40d983ba03ca069ca8b049101b60cb806c81a30bb45aa404180822d22067c59103a9032e0a0814c818f1c4418f40b995262d22059c17f136d020630680808153066c5a64029869200a2052c33916a902860468706813705a404b408d817e1c1203dc4af0b2a0712039c5a10385004e0098b5480df034c4e940478a3a1df201fce7b0449004e01f861b007e0324023806f16921e5c433898d002600243a78ad1001225dc3cb8b011222064a037c047001201bc127807280df2d243cb8867131a011c037801280e72d243cb8867131a2acc0dd406f8f2e2c042f68ad10325011e009803f0e462d42018c3d51206253a009c03f0012004c30a8748802700240098031006b2c5c35a4031807e00c426185950f5100c60098031006a2d245598b01001225cc3d2806f064100d6092803e8063238c0098031001200fc45c8293061e117c580897313fe266c41e8bc9065e0f2a018c0131692219c01f8ab311722c0409283c7089d004e01f800916a2004c1a3848d0e91004e2ca80090e92130c03d88e3006a023438b886901f2281c0f1801310be00c448089870446106201ac03500121d2401f8b51076a117c3fe4035807e03245a488670f2e263404d8009006a1ca402340359692219c559879711c600243a4803f143e165415d8139162e2bcc45588951016182c21c894d006a231452d80731009026e04d803f0191026e165884f16922acc3cb886711c6002450f8749007e071c09c8af3047e202421c407b807e0024092874880e71b9c4d3406f96922c04433893280db068c62d406b8d4e150a030ca071379011e58b8989191900fe1b98008807727ec44c403596921a0442140339b8219bc4a2400996aa002425740318af215a2013c09d04c1006602e803e80132d540138b510062002401d88670f2e011c018802716a22d540198595120a00642f583510b6a17ac0a3889705760edc10b803503d5011e0df825d131a036201dcb55006209745a44035814a2232019c009004e30745a84031804e2d440048b550c2e186c4be8b750dee291454a8130804f00245aa8031004e17dc09b800916aa00c456085b300e6264c4c880330ff62d54018806100121e5c01388e3147a2bcc559803516aa009c12e4035935e212c1d3888f011a29cc53b8a65129623e452c403396aa009c5a4825c804f00245aa80310032022c15b814704ea0a0c309860d0bee009c5aa80311582002458a8072804f31f4295859501a2011c019812904c2009c2184031806a0064004803b16921d2c0188725144e078444b806a806300ec5a4886700121e5c4c6803100321d2c5aa803511c616544828af3028e0aec0e987f109ba13ac2778237005e06c42bd822900da0eb41d583af04ae06f2036c3f515120fbc19f87b3166501ae43f813a80772d5401a825c806301bc0048a3d15e62d546578b9d0002264c036800900322d5401a88e300de00ec035857710a20a5c5798a3d195e00441138b1514da3074018814716aa152c07d8b2304ce07bc3fa812e80df00245798b9d13262644036800915e628f465780350f2101b65a489af025d013e2b7858b0ad100ee004803b006a2d5412e403b969215c43cb8869131a0c9a01acb550c2e186c13a827d0c261834019803b16aa022401980090c2e079c2ca890515e6186c141827d04ea0064471806d1112283442a804f132220145f686ad046a17e458782f9104225641f68a4d149e119401a406d91c62d54044857700121654023890515e600640a381d301f607c437e85e504ce085c0de82f90612208419985f9161e16f4278895b07da2934527878707722464025867b13f900ee0048b490f2e219c0f38b550b2a) (ReplayFast.packedGroup 6 0x23242e187eb015209ec05982ff06261f0a003c00316aa00d430b80a3003623bc003828d05962c5448987d705aa289c3f583d5157a1a440018b550c2e0a3416580a307b20b1401a8b1505620af45a883ad003612dc2ea80810b9a013c01581331332254415584d305fa21b421b881f091e1e7c37f403b96aa12dc015400791de2d441d6800316aa185c00d82390476289c3d885d50102001c5aa85bf0b320b02003c03b052a0ac440780d701d20bcc0f08a8901de22a410d8007125e2b544f5403b9d9a036c001809f04722d5411d87b10036141466c80a3006a2d440008d73011212a401f8ed5058a2c5403684b70c2e013c04085d51eba3c2c4778a2703ea36ac1d682f112a20bf405d82ff0bc609ec0548051059609a41fd83d9157a00ec2ad88a30f3e1b8c37f405181b61974001809f16aa00d46e0866f023a37b473d84a71d1e1dd4766851d16a2155c16685ef17a60d343be85090146006c0fa855317221c0c0978d73058a185c7cc8c8500a23574770839b1dd21a4c23487271eca1d4c09889090e6a09fc217405183ea262446680c508722164582827312062af44e389c3036201441aa40a9962a1b7c29d882717ee0992036c8ef0146006c0018b550472289c0fa8b51006a1e5c55980010b722bcc51e806d05fa0bcc52c85e301521f2a036cb150f2e2d441d68a89084e0c744248be30c121b6c5f3806d086e078445440db96aa185c0b98b550c2e32e40018b550146006c30b80db051a0b2c01a87d71226289c4778bbd096e21443f540db96aa185c11d823902cd03163748b1d05a502a641387d7112a21aa051c0a915ea028c0018b550c2e1654261856112c215e406683370512198405cc8f70641016e10d805b07e902a65a880a30bd603ac5aa40a380362eac11c823b09ea238c51380a313fe25f44fa40a380062eac08b823b04722d5427a801b0b52141466c8ded046636ac04f82cd0bde2f4c73d8e8f16a619bc6e08113071a17cc32e8c351e163e642f58f7316a23b342ab834d0efa02a40018bab0b72172411c80a281533d7412e84cb0a1235743c480bf095200fc76a8b910e062d8c7c8842f120e3d9423487370ea61c9c15d801305e21a4c6b9839a81472d445aa8961098617ac027857309de137454488810b620fc41fb85e307f221dc4078ba08077257401d886c813f0b7c2db8d5c8113049c05f406d81d225c4435879f10310146443889116c10106349819514c500d611989ce8037006c00182bb019a2d541e4861710b6166c11d84b70a5d006e00d861716a9006e00185b71692006c06682bb07fa0a9c1468033006a27fc5aa84b711c6010414e804f15ea16fc2dc82c50cfa007c19083cb07322ab4214889905fa13dc27f8191098a1bac43a82cf105216bc4a440418d9a2acc0e488b4806b000c15d828d047608e40b34033904a2eba017c65d10f9006e5aa8003019a185c42d85b90b8e16fc2e4823b05760ff414e880f0792007c027801a803f1664160401b96a204cc4a882f3193e041408784d2802712542cf400f92ea05dc1e540038012000c007809e802314240c2400f8006002401a8b5500220024001852301922d244338af5001e2a543c6806d01520e62008cb550c2a12bc2ca85688007000c2578b548007000c0098b4916a22d542bb883b0022006c00f8040802300244c48a1f0b2a000c5a480130aee00445a88473005e1c5c32c402f8aee00241288630802303a432c4003800612bc5aa4003800600244c48c4916aa1d6c00480111626000c511872513122d4423988cd00d210ec56080d50dca262c43f8188802300240018a2316a22624239872510ce2c5c12888890dd20d0c0088b55134e1ee43dd85950cb22ddc30d855f089a00cc26c802e806726245a88a8907ca0c0c13288c5084e26ea008c4bd0962275a001c00300220b0c0318493015e2a42008c00913120044589800300c62d542cd8183028e0aec1228459150e014404480330c36185c63a8a47152a287c350403380c60aec26884af10ce20c42dd85790065022600284aa80a3213c249844301622be2019c8d50171004600181470576011415d814703a62d54004800300c60aec257813d00e5000e0048b551312287c4718033000601a4008861b0e462d42001cb5510ce00cc1618009143e2624471860303fe2d4423984af01b6000c00d802100460a8c04a883302ae1e8c05186d9023e111c13a80650646012c00688530d1608b43c683cb125a2b244a6400381b600cc0d78b550b2a2d4404082c30012287c4c488e30c0607fc23984af01ca27ac001827500a206bc2ca81a0800733b431f897b001207fc66c806f105e2d544718989143e004c257860300662d4404080db01ca27ac0448d5d011a197c4298f0b0b2a064c0018b510c2e175409284c08007132c7b9811108e63b347ae800d1b560284062838d02be147409188bd00061dec7cc8561027d048e0d785950341004623089eb00220352072c447024603942f24123835e165423140db96aa00244c48a1f16a211cc01981af0b2a292c0d7859501b5014645e805700a2048a0a8c5750ca904961d68b5081db29ac3e4843081cb015c0ac403399da18fc4bd800903fe3364037882f0222287c4c488e30c062d44239801316aa12bc7668f5d1b8217bc3378b1704a2039457b80ed07523c2c566846113d6)))) (q (q (ReplayFast.packedGroup 6 0x17dc09280af0572238c5a38a07169606bc64b801f006617dc0578b4b192e06bc5a381ad01522d543468c7d03ca020c13080750145007e5a48b55095e297400f85950d7e14ac2c68057124602dc29980a712da01dc09180e9032a1e6c3068c94824b2d1c282803316aa0db45a540a395460ebc5a8408596a225f457a886080d710345a840339bda39ec6e08cd70e8619bc08e84a7026a3b845a38b4b1ae6022441785ef17a617cc0358e8f0cba2d4c61a80a3169235741cd8b55010a063458a81a31f322d447668557069a21940a98f0b0a0a04ec6768ee9019600ca042cb4b026a37b466b87431ae6022441785ef17a601ac0518d5d07362d545a4865d1cf63704337811d094e17cc7478b53186a3b845a38f7309960214676815301963c2c60b8e83007e07cc0568f9901ca2cd40928f5d003502162ca84af16920b145a3868310f2238c503870d0a0a128c55b85690abe00343b0817f08a625d42a380850afd028e035865d1bda39ec6e08cd70e8619bc08e84a7169635cc044882f0bde2f4c2f98e8f16a630d4770813516aa028c0c68f5d02a63c2c0ab8b4b16aa028c5a3812704b9055e5a88ecd0aae0d343bd88650a121c0c7cc80f1166a00fc60b8dab1b69028e5aa8b4b043201ac32e8ded1cf6370466b87430cde04742538d73011220bc2f78bd30be63a3c5a98c3511c604d47708b47140e3dcc26584af0b2a24140a980a91e1610ac3bd80831d9a0d3443287030746046c579867f1f32028c43c86830f2e2acc12986290559046e7b98ee11bda3d745b18197166a00fc60b8dab1b69020e5a5815311c625f457a825d11be28a44e4802c80d701ac5a48b5516960aec3fb81d10106054c2cd806309262d1c4f980cf02362d1c341897d0bbe238c0ab86d282372d4430e8587033a0a1c08d805b03261a9c4af81a108f9068e5a3897d15ea204c3ed81948343238c4ad897482a7186c55d406b96962d1c5aa815316a215440d0814900d5054e5a580630576160c2a884930c3a054c2c38193033a1a9c18581d7156906863868a0712fa066e3328542811b02346e4401b9ee6132c00d41979ee6132c3c4803a832b0aec5904193875e30aa0c6caf30619062612981fb039a09ca09acb4d168e062450388e3088a04d40048b4a826b06245aa8b4b0c2e238c2f582bb026a205c4be8b1f0baa2d420c4cb47169a06245a581ff0011062e5a38953079617fc42e4189969618645d441859dc2155c2ce4051827e01420b8c70d01d22d2c2d082bb0b6a018c0b8418382f21c0a0bfcb4710f21d7c4728b4504e505f65a386c3093500565a3868310f22d1400a80e9022905c6038817081871cdc06141798aae2e420bbc1c116a905ce12e8b5482d71c341d8416787660d64017415991de20fa07acd5d19ae2d1c0c680f482af16540a486a712560264420414d840e02820a0cb550b3605020a4c2bb01be0afa0a3c2cd0221050e0bf817d0e2a19a20a0c6a70ad504fe38a813e82531c54094413f8e220f4209ec1e91da903ae7ae80ea82771c0c7ae877d08d21844078412d81d22e5c2718c07154d04a638884a0824f284c30d861712fa0cac38887150941043e7b3810e80773d74265803a824b22e45598c4e82472bec4c286f4823f0ea430d8148821f3dcc3c78f7b1f26040c1a9839301f503f609b80fc81eb189438440f19eba3d9409889090c8203ec0b5835281d71df407540ef9dd204b2075c611183e01b2072c703074604dc5ca81071f2204ec1a940119d9a2d440af8010805f00bc13340db93221bda06bc989165903164c48b1715c902ee58b80ba818309841c380f48023025c28e8010817725dc57240a9842a02a2059c141127602fa054c2bb0501028e32e8e8f1cf619bc6e08d5f05be047425387750a3a1dec7858d7305c220bc2f78bd3069a219438183a30f12041c1a980fb0c823e445ca84691dd23b5401f8c17178a027e1cd893b182100467708557002102463a1893b0c7d00ce0198ed480db3dcc7ae84cb0285014657a8b15071500ee7b28f91120e040c324803581f60d4a019cc17007d00be1848a84805708bc2e940118ef6004200dce7b1dc200fc741802f040202b4094814c802f09340604001800212dc5aa40018002185c5aa400180022d545a485770ad230e2003c78f17650006001801b01462d5430b803501b600042cd800713fe12dc2b589830b76238c1a2857905fe0a3416589130fae2bb2003c8e316aa12dc5aa80030c2e00042dd8579000e0a3406d82b1057a005c1e382fd0055005e000800316aa185c406837506f6028c00d8007051a0b2c01a8b1505620af45a883ad17c6001402785d50102173401d8999026612b444983e902f2099c048801701e100ae5a883ad16aa185c02785d501022542003cb550002185c2cd823b04721a9c2b5400191c6000c5aa8617000e0a3416580a301b6000401a801b12261f5c51389ff03ea226a003cb550146036c00084b70006185c01a801b047208ec5138b1515ea23dc0158af511ee289c47787b103ea27fc44d8007122500ae46488e303ea170c3f54007806621ec3c988750f3a27fc4488be713ea0b4c4e68acf08fe2b2c4cb88988003000c5aa80350c2e028c00d800711c6289c0fa8001051a0b2c1fd85970ad500065a883ad00062d5400388e30146006c51381f50c2e00d458a80010b8e) (q (ReplayFast.packedGroup 6 0x2d442ab80151d9a37b466b87431ae60224417818717a60d34432865d1d1e39ec5a6866f1b82047425387750a3a1dec007861b1e161c0c1d18b47094633b410c802500c236ac3148db50776305c31c803f0d262cd43938b950ea603f201dcb491aba0e6c0658c17007e2cd45ca878f00763e6402940398e2a00b2007cb5516962d340078af5168e1b3c50980391696097201ccb49095e003433688f702b22bb2007c00f168e281c24c8b5516a2155c7708ecd002a19747478ded1cf6335c3a18dab028e129c3ba851d0ef60b345a3800f0a0a33b47858b4d169635cc04488cf1b6a2f4c1a681250e060e8c7cc809d16a2007c01c8231045e2e9c036409d969235741cd8077013303c459a803f15360f9c050835911b20eea03bcb4910f21a0c4718a0715e62acc3cb83bd0f0a11aa036c5f7015e1a3431680c08073003c7858b4d007206347ae8b510aae3b8476680150cba3a3c6f68e7b0cde335c3a18dc1023a129c3ba851d0ef614245a58d73011220bc0c38bd3069a04943818f9901e22cd401f8c171b5636d201cc00f168e00e4503849880d72bcc3d78ae680732d5400f8015168e003c02f8039169a2d2c66b87431ae60224785862900c32d447668ded0e8620bc0c38bd3069a04942ab8ee10cba3a3c73d8111094e1dd428e877b0e060e8c08d405f969608bc118868d18fa098201ccb510aae3b8476680150cba3a3c6f68e7b19ae1d0c5a58d73011220bc08884a70eea14743bd8f73168e003c2828ced1e1637040c38bd3069a049438183a300722d4400a8ecd1bda2d2c66b87431ae60224417818717a60d3409285571dc219747478e7b0222129c3ba851d0ef6003c78587030746238c5a38a07169a21e47cc806d15e62acc3cb80611202181a01ccb491abe009410c83bb18621e843a9803f050a02dc5ca8f99000d003e00a807716aa2d2c15d8039001e23345a68b47169221e434184af001a0564108805f0f26209449086050fce1f8c3f2864b0b0628ac55f8c9280bf2d345a38a07131204a40c4400f96aa007c5a5809900ee2d445aa8b4b0576039c14585951ae63e645a68b47169221e40078b49140e238c035400f8ad600343f888ef140e25d4311844d0882239430582fd001e1e4c3368605086e0f4a007c01500ee2d245a3897512b200e47668ded19ae1d0c6ae80bf105e36ac4678bd3069a2d445a68db5182e00fc76a81790cde370432e8e8f1cf6044425387750a3a21e4341800f00be0f2c312844b02c233b415180eb03b6067c39c4099845e08c434687b1013901de5a580c880c3238c030405f8dd22c5c5168b4d168e281c4c488e30e1a13cc0c5887304aa246a01cc03916922d2c0644039803e00e4118822f16962d543d8856b0b2900e65a885571dc200547668ded19ae1d0c02f8d5d017e20bc0c38bd3069a219432e8e8f1cf637045a6866f023a129c3ba851d0ef62d1c43c8683169635cc1cd8f9901ce281c15d88e3051636ac6da8c17007e3b540c28ee9074601ac07881390e6a1d4c393869306b223641dd8a6319da0034386803880d72acc480860880bf2d2c064401580d6005430b8b54802b01ac00f8277002a2d3457a8b4700be2d2440980e90bbe21e43678b930926053c4be840d14f22d5443084bd0bf218343098593062214b45a580f7022901ae00a8b4d00be2d242ef806b003d01c609f8cae80d72d545a581d10292166c03f86a70ad5017e5aa8b4b0b3600545a6801f168e017c11d82390d4e15dc2b6405f94262d2c2578a7912fa17e458a849302e2066a00ac01516a9014e0c68076802b005400f8bab047208ec0a08b4a802b00545a38a0700d62d2a00acb51002a124c30e8b47140e007c5d3822f046223042c386a700be048a00ac49316a218745a3810f140e2d3400f8b4b0b36018c0e881b100fe161c0298b15002a2d1c5a8810f169a2d2c00f81d100fe014c58a818d0c3a161c03182bb09a2166c2498071021e14145a34071829201c4353830b0f7a22fc55a830514da03641c2401596921a0c07f814910e2005435380b105a6238c1e58975013103fe5a3870d0bf61d143a6881880a718742c38b4b00c6166c15d820509a2124c18880530b3612bc18883db0576124c067861d0b0e018c50385770f820d2c0c984910d4e09041cf847d0c1a03fa029cb4911c614140a4839f00e21a9c0298a85072202644ba405f8e1a017a092cee10aae2192091c1a90615017e00f8ba703522d345a380af00be055449887650bf5043e0fe8b4a81071d8c04140779ee601da07ec10f016f3b8423c4085810a2b7a053c989162e333c0624077899601da00fcb4b168e007c5a681ff0011028e05785f7192d02763e8883e803f007c5a6408598262b92041c97d028630b203bc70307462e5407e401f803e2d1c5a58a0716aa054c24c406b83fa1262019c14301a9009e36788b0803f01dc5a38a07169204d400f8b550066049405782b911c62d2c041807716922d1c09a801f16aa00cc5a58a0710f21a0c0be80e90e2a04fc0ca806b0c1a2d2c04380af057217dc0d78c970d1a0da42ca8b1519822794541844914f632041508026810726140428ab715f60d845a580af0bee325c1b485951686112203bcb55003e00cc09a8085169602bc15c85f7035a02a4346802506d218b4640838704ce03042c3809c80eb10345a8401f8066) (ReplayFast.packedGroup 6 0x2c5453d8a6d16a2001c17d8b55169600642be802505de0144257843509722cc400a40c181062efc07740bb972a1e3c03d80bb06a5027609b809c817703ec04184ca815b2d340108af5015902de05b80fa815b00444be8860813b01ec041816e80432d540038b4d1696002430b82bb013a008411c82d680432d2c5a6800905762d5430b809d015a2ea43858b4716aa185c0ca88e3169a001c5a88a0300420b5c150896a815b2d245aa80070afa185c25b80ac816f2d8c0414027968e21e43418026815b15a461040a98662042a044c089106d02860808a9a813b08ec06f8286803f335c6b98089168e007c3f08100808335cc66b8d5d073601045a5407980f2236a04dce8f027901d62ab8074804f009c5a3409982f605d40794013859217c400940898e8602245a5408f969618fc1ca40859f22040a041cf91180501ee7cc810680ef30d43bd40758ef21df202dc05b1695013e53780ec806f013c5aa401f803e35cc31c890d006e2d2a037c38d02bd018617a815e806f00dc45380a080a302a45a5401196aa2d2c2ca80070022130c2b0801116aa185a010c021168d00b657a80ba802300445a3802d007500fe5a581af03a100e658b8084805b001c5a5807b16a9008633b8810803f01bc5a5401981c6006200ec021003a069c0f24011969600440048b4c802300445a6401b96aa16542578560802b023c1304011800e2d1c0088b490aca238c5148015000e00445a48565168e2d2c4718a2901522d540128a070b2a006c25e802d13be1c541ad898515f62d0c017401b80222d245aa8b4b000e15945a3850519da02a4012842b1bda335c3a18d73011220bc08882191abe0e6c5e2865f17a60c6c7858f991dc23dcc2068ecd099602942a18e8f02be0d6c28e802f0ef6081c3d0809b024a039459a833b03d100565a88075007226b2008cb47140e25b45a5801f168e001c6f68b550a0a33b447182bb002a3c2c43c85951f32335c3a18d73011220bc0888f73007e12f42b0860d0c2601740308d5d0736032c32f8bd30636132c17d80a50aea159c1af8011140e036c5228bf5158a2bec1f540119eba00446b98cd707362d1c0658b4b1bda305c2fb81af153614ac2c68dab02da0282008c0110d9e2e4c4be8a79025a10140b185f90036053c5fe403f9696007c5a380071bda2d542828ced05763c2c2ca8f9919ae1d0c6b98089105e04447b9840d00a235741cd80cb0cbe2f4c18d84cb05f612bc05285750fe2159c306861306be017401f8f5d0022305c2fb804d15360da45fe8dab0299018625e8b47140e001c01689df0e2a29c41af835d15f60b6a02ec521169501465a5801f081a2d1c0038ded16aa141467682bb1e163e6466b87431ae6022441781111ee60864012862d0152132c2a182fb014a0d7c1ad802f040e18e4486865f17a60c6c01f8f5d002236ac554403f95e6089c1f5401f96aa01ec003401b84122d2a00acb4710f21a0c503817c801f37043378334800f2d1c00781ff000d003e5a6800700122d2a003c01f001e001c11c823b17562d1c5a5835109ea092a003cb55000e007c007823904762d345a38015142625f404181f7169201444094015801e0054770865d1d1e37b473d8cd70e86007c6d58147094e1dd45a68233059a17bc5e98b53186a19bc6e08b4716a23b342ab834d0ef6049400d8d5d017e12a401f8ed5030a0e8c03b8f5d1f322d2c6b9839b00ba3c2c2828b3519da3d940988169056a018405b408380a20caa030c7530e4e010607a800500810176007801f047608e45d58b4b0b8e1ec441f401b803e003c5d5825d1695001e5aa8015003e003c11d82390036238c6768f990b9216fc32e8e8f1bda39ec66b87431b56051c2538775169a08cc16685ef17a62d4c61a866f1b822eac5a38b4b1ae60aec04480d10e0212a478585791d0600fc0f980ad0e060e8c00386cf15ea25f416c88630cfa08f45cf40079ae62d2c7b98ee116a22cd44c78b95000e02dc3a9872700820e6c31c8d5d040e326a00dc01f001e171c11c823b17562d1c28287b1107e2d2a007cb47001e006c01d861b16a900ee503849880372d3401d8af5003625f4430401b96aa007c02f8b55168e2d34007803b00ba2bd43678a131bda186c4be8f0b0fb6238c7cc8b11010627e40308f5d002a19747478e7b169a19bc66b87431b820474253877500362c445a68b470d9e284c3418879172617f424f886d093a0ca43b387930f9e2e7a00dcd5f017e20bc0c38bd316a6006c60b8dab1b6901865a4868310f22e4c2fe849f10da127419487670eda1e4c44d405d824e2d5201dc03b16a9014e2fb80af00ba030201dcb510aae3b8476680150cba3a3c6f68e7b19ae1d0c6d58147094e1dd428e877b059a2d1c00784a319da186c7858b4d169635cc04488cf1b6a2f4c1a688650e060e8c0298b51003e00ec0078231045e09dc03640539692357403b839b1f32026201dcb510aae3b8476680150cba3a3c6f68e7b169a19bc66b87431b82047425387750a3a1dec007861b1e162d2c6b98089105e061c5e9834d10ca1c0c1d1803b031a3e640788b35007e305c6d58db480773b845a88557002a3b346f68cd70e862d2c6b98089105e061c5e9834d10ca19747478e7b169a19bc6e0811d094e1dd428e877b001e186c785870307462d1c2518ced1ee600ec5a58f731dc2))) (q (q (ReplayFast.packedGroup 6 0x19bc6e0800b0002155c77080031bda39ec32e8091094e1dd44d2882f030e2f4c5a98077108a2cfc46d8015004d00760078d5d16aa001400080cd0576007430d80151ae619bc6e0800b000637b473d84a7003e3a3c32e87751dc2155c16f800116aa186c059882f030e2f4c5a98077000a3dcc6d58070803b35cc3378dc10016000c6f68e7b094e007c747865d0eea35745a48b55000a12bc00085571dc20f84009800d1b5600441988ecd0bde2c645e98b53069a0494019400f96aa001400d8595095e15d42b3811f003a007c00080cd0576010c0078074802b3b34007c97d14f227fc2fc8008800b033415d8b55000a047c00782970092063c5aa84af00861e62007cd5d000637b4000801f16aa001408f8091016620bc0c38bd31ae6027c785865d1d1e02d43ba857505f606347ae8b150cde37042ab8ee10b2a12bc26585671b5629e4056835b108a3b3459f8b19012e14240928703025e01ec1a980fb010605942348ee901361c9c0b38692800b007c32e8001031a2c547478d730cde37045aa80031bda39ec0028219142e3c2c0488a79134a3b34417818717a60d34092870316aa000c50b8f0b1eba3b842ab8d73001637b425387751632142400084cb025e36ac03d884506a62cfc07d88db0181001600f865d000637b4000818d162a2d546ae82df000a186c78580b314f220bc0c38ecd17a60d3409287030095001600f865d1d1e35cc3378dc10016000c6f68e7b094e1dd4770855716aa033415d8dab066217bc5e98b5300ee0f8414a82a7051a35745a48001031a3d74040897b0b2a004c25784cb00ba00342b5803700223b341a68021024a122c1d484b3069e18445a18bd513aa02c421b811919b202fc0c98261108a27cc0028b3f028a0d6446d8ced001e0dbc5df8737030a0052002c4af0b2a0b14471818d162a27cc03e807f00ca015c505820b04ce00bc0b0800512b632bc10e86dd12820f5452f8a6b14de273441187ed144a0abc5ad404b9e163d7477085571d1e35cc3378dc10016000c6f68e7b094e1dd458c85090002132c097807b06a603ec041816508d23ba45df88db167e36ac422402980022c5453c401582720052008caf50021007e5aa859b019a0aec02287f703a2121c24980630002000c6f680810c3a032c6ae801f0006000458a8b55010207440d884870b362a1c06682bb00c6238c014861300b6012c5aa8493141a24940a58193153a0c2c40b827b0941012e1928115029202c40ad815d103620ac49280dd02961a9c04c8caa8053124c5aa828d0ad601fc1a483790d4e0e1c05580590e41007e7b989250622029406784af099601740c983db0d4e098455888e3070a311413d80290096256c0868073108228bc2fc8ecd141a36ac0358f5d003d032e249804513820f043e087bd00fe0c141858387055103267ae8034818f1a9c45f402b96aa1a6c01540bb800226245aa80b91876288c26a8a4712e21a82015c02b0e6102e630d8722816f0bbc4608261033a028c3e682a71056064436a8605086e1ae2056c46f012a109435c8b6f15c900867858ee10aae19747478e7b1b82024408e84a70eea2c6428482971aba36ac05982cd030e21145e98b3f069a236c0928bbf0041027658b8ae2803f39ec3378f0b1b82155c77082df023a129c16685ef17a617cc03c8b19003d01e60708079167d018632e8e8f1cf60b7c0a384a70eea3c2c0598060808723bc237836306b604ac01781d3094a010a03acb550c361834309866f1b8200042ab8ee11ee63b340018ded052e09bc14a8d5d0dfa36ac16f8113059a17bc5e9806f163201c401e82ef04c201d426340798166211203ac46f0b2a24142ba82fb046e14c426f84e7090a107c1ce8aff168101c67858e8f1cf619740598b53108a1914013403396aa16542b0865d1cf620fc6d58295053a0a9c7478f73006e132c099803311b62cfc42280bf01663364226811913a900ce7668027177e3c2c0c2844d13aa0e8c21b80350c663d72008c8ab017100265aa88e30dda27d410b84971441001e0088b55000e185c0048b4d0c3613545a3813f131200cc35089b9018d018603c804180ea0102003c007169a00240088b4701f2262403484a0808314245df818300690066747809b178605e403a8018800f001c5a581168033142400c403596c604bc01a40278aae3b8411581250e060e8c5df80ac80431c0c774846902ca021200fc509017500663c480b68013001c00480a4802b059404e4009800e2d5400c8071023e3c2c5a68011004206347ae80271d9a3b842ab8cd70e8636ac16680151aba02fc4678b4b001237b40308b190a122f4c15d857519da19bc5a48b470b2a006c26584af0ace184c30688ef019204fc5358d7300ba0e6c00f8b3f012e0494381812f00f60d4c07d808302ca11a4774809b0e4e01046e080af14ba17dc03280d3140e2bea064cb55169a004401084af000e15d458a8caf14f6195428585110a1e27943784071968e01c428240bb8f12049405bc07b0e0602dc1a940718032001c08f8b54804f00845a68011168e00545a48af500e2009a056cee908d202ea042c137006b020c0428034813b02742654019802a2d445a38b49140625b200ac0ad16a22d540088007168e281c4718b4b002a04fc57d8985004a01445a1854306b600ba00acb4d002200840568b51031a) (ReplayFast.packedGroup 5 0x10dc40a81d305ed00667b98595099614d42b388ef049633646d580bf01120e6c0c3884517a601bc59f809717d200643938693015a067a00ecb550b360e0425e80d68027023c05f8ced02d63362007c001000a003c7668af50189003e73d8d5d05be000433780051b822d540018ded001e3a3c00e8f730996004c30d80a701663d74417818717a60d345a98dab00c1004e00e84cb16aa12bc2ca8f73001e3a3c73d80811aba2d243378dc1000a35cc15d8001000637b414683e100261fc4006883f002236ac02e83310bde2f4c1a68b530042238c4c48af3013a015430484ef09d6293c21b860b003e22a2010cf5d00c2117c1d4889313aa019c3d8807f1982079200fca091131007600788e30cba001450f8e8f1cf635740008b17131235cc06682bb16aa000c6f68069119a00b426a80d505321b9c07c898b19b2109c05f8089030e2f4c1a6801d0c36054c24583a907c225e44ea87b1086e041403f8815059e00c4032860b08ea29a440d401d9ae619bc6e0800b000637b425387750aae011c002800100d2262406a80f919b206347ae8d5d12f63c2c506850919da023459f88db177e05e4381801d01861cbc3938dab062900760b284cb0109003e5aa81d10362033415d80450cba121c6ae8001000a2c5c6b9809f0166003c471800516aa166c5438487019a0aec0008069143e2c5c4c4802d04420f7c06a8a0d03a60c942058994801f3dcc26580a700763d7466c8dab1cf619bc6e0800b000637b42538d5d05be20bc0c38bd30be63c2c5a48001108a01e459f8181008206643938693062a22cc0db400596aa000c002800f0576022c06689c1045e01b200ac97d18a1003e0018b55019a0014007803d08de022c34d80b6801f35745a48b55000a35cc05c809f0166000c5aa8005001e02e4785808b019a000404080151d9a25f44ff8029019a0aec2fb8008802b19747478d731b5602a46f68e7b094e1dd477085570662233c5e98b5300ee0d340928703074619747478d731b5602a46f684a70eea3b842ab8331119e2f4c5a9807716aa005416288e30cba3a3c6d58b55010e155c77082bb1bda3dcc2ca8a5d135206bc1b484af099601740c6806500a63d7411787cd025e0674051819100f60a9c415809306a6181415180fb15d6020c0b284691dd22efc46d80a11b0e23643f487ef079616bc2d14015804e236c05083b315ae005402f84cb033a028c01a882b0c123d7200ac18d0a9e0322007c0af0116033415d859b00c601142498a8712d2074402c826702aa1a9c18282e5082a2ac412381090339001600f8e8f1ae6033415d8b550006001400e8219142e36ac0078f0b1ee6)) (q (ReplayFast.packedGroup 4 0x33415d8008801705cc3f88b49000615e40028b5100220f82002c00b000a262406682bb16aa000c0078a17138208c4009800b16aa033400182bb001e2704118822f0002001426a80c7143e2d5402740138b2a1a3402681af095e00942a1896311de02f450f89b30a6a14a2007cb550006002c00280cd001e00f42ba80130b2a01342578567067a23040ce829516aa12bc309857505f611bc040800113122c5c0168039018a088431a8151012a14c421983e280272d5401e80cd05760a34118802a801f39ec5aa800b001e00fc74780031bda35cc6d58331000200146ae8013119e2f4c5a980a9094e19743ba88e3143e297403284cb095e06bc2ca804d0d1a3dcc5a48989005a00e47668f5d1816005c30d8f0b013e010446d80a111b22b5c21c8c5508c5005e0d78b550b2a033415d828d107e005c0d2400f8002001426a8b5500160aec00780050002135452480bb0015003e50f804e80172d540058001000a000c0538577018a05844c48b17019a0aec4e08121142e014401282e711c6008c50f89b2801735746b9866f1b82002c0008005162e26245aa80031bda003c05382fb0aea3d7400e8e8f005a035c5728ecd097a05440bb8f0b0032001400080d7097a2d542ba80a705f6262458b8221150200b423780cd057601a406a80ad1152) (ReplayFast.packedGroup 2 0xb4d000e2d2c5aa80030002186c25787d880032d54000800516a22bd44be800b0fb600542fc80088017006c001c00b16aa186c0068003053d00365a4800516a22d5430d8003001a00441f0400b800200145a88af516aa25f400587db002a17e4004c9ff12fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40804000800a0000084400000000000000000a0008000000810040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40804000800a0000084400000000000000000a0008000000810040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40804000800a0000084400000000000000000a0008000000810040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 59, 87, 101, 103, 174, 178, 183, 205, 207, 219, 234, 243, 250] 0x40804000800a0000084400000000000000000a0008000000810040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
