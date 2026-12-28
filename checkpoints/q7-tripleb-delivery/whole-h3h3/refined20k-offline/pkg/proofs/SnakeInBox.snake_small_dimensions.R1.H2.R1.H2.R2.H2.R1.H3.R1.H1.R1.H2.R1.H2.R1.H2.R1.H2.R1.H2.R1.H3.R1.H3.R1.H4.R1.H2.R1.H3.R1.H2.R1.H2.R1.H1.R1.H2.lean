import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc214426811) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d432845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822f45689d)) (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2744888d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235462855)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45582b) (leaf 0x17aeee5da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa1d42a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x620bc1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842f85d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c437869) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e2bc5588f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xba1642a845) (leaf 0x120810))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be33c6388f)) (.fork (leaf 0xee19c31827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0xc21742a84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16228448889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b859)) (.fork (leaf 0x10a16d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2b45282d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ae15c29847) (leaf 0x124818))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023c4768e9)) (.fork (leaf 0x112a23) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c460881)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8d6a236)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e62dc59833)) (.fork (leaf 0xe615c29813) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de37c688cf)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x15222414809)) (.fork (leaf 0x13a2544681d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21642b819) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1da1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xb215c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da394668ad)) (.fork (leaf 0x20220438841) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234466851)) (.fork (leaf 0xe21a432849) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0xce19431843) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1aa1642a815) (leaf 0x121892))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16626c49883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1111d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1b434865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x6704e)) (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbdd742e6)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1762dc59893)) (.fork (leaf 0x1a615c2a853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d42a835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744d895) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21642b819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744680d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def45e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b899)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0x10218428821) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xb215422815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a839) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee15c23817) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15226444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722a453889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x87)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbbd702de)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1aa1742a853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc33857) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b21842c855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b42682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1111b9)) (.fork (leaf 0x1ae1642b817) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1da3345686d)) (.fork (leaf 0x18622c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b452825) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xd619431823) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc78881)) (.fork (leaf 0x117197) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x11c631460))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6d66234)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 2 (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1d42e855) (leaf 0xced96242))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43d85d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a433865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x15a29416825)) (.fork (leaf 0x16629451883) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d89b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd219c32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3446684d)) (.fork (leaf 0xd219422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbfd782ee)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62d459893)) (.fork (leaf 0xe615c2a853) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca19422825) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e89b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea35462855)) (.fork (leaf 0xe21b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722dc5a839)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xda1ac1682b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842e821) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb1d5c2b6)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1aa1742c855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021e43b839) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c631461883)) (.fork (leaf 0xc21742681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10c14b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4748d1)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3184b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee19c2b847)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb9d6c236)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e62ec59893)) (.fork (leaf 0xea1742a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be3446784f)) (.fork (leaf 0xee1bc34867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2744681d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1b21642b819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc4c897)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3945686d)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e234466851)) (.fork (leaf 0xf21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3045e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb5d64234)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1aa1742a845) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0d416825)) (.fork (leaf 0x1121a1) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19a31461845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0xd618c2582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1b23542c855)) (.fork (leaf 0x1d22c454889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x72064)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11d88a)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62dc598a3)) (.fork (leaf 0xe615429813) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12222408809)) (.fork (leaf 0x17a2744d81d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x17e6f55e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233464851)) (.fork (leaf 0x1d21a433849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232462889)) (.fork (leaf 0xd619c32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x10f195) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x11a804)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xea1642a815) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742681d) (leaf 0x128820))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16625449883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da394668c5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1922a444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3346584d)) (.fork (leaf 0xca18c22825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x1b22e44c889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbcd722e2)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea2d452835)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c6588f)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d479875)) (.fork (leaf 0x16224446889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x18624c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0x106605408))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e3346588b)) (.fork (leaf 0xe61ac33863) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f478881)) (.fork (leaf 0x1422644b889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb7d68236)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa1d42a845) (leaf 0x122814))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c66891)) (.fork (leaf 0xd219c32829) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde19c17827)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2744a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc568ab) (leaf 0x17a6ed5d8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc0d7a2f2)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62d4598a3)) (.fork (leaf 0xae15429843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1942a835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d432825) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744d895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2d45689d)) (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a472869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021c436869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb155b2b4)) (leaf 0x1de2fc578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xea1742c855) (leaf 0x120890))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43b875) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xce18c23827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e899) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a631461883)) (.fork (leaf 0xc21742a81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a228448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2b44682d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee15c29817) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4768d1)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1b43584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x109145) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb956b236)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba15429845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239471865)) (.fork (leaf 0xee1cc33837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be3446788f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x19222424809)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xee17c2c857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x20220430841) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e234466891)) (.fork (leaf 0x1d21c434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2a452825) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d234464889)) (.fork (leaf 0xce19431823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea1742a845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1422741081d)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2781f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a626c49883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69853)) (.fork (leaf 0xf61ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da344668c5)) (.fork (leaf 0xda1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x6d05a)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc32835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d80a)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe615429843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be344678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4681d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21842c857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822e45b839)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc2f83f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1aa1642a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e42c839) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ae15c23817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6284d)) (.fork (leaf 0xe61ac31823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x4e01c)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbc5712e0)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2d452895)) (.fork (leaf 0x1aa15429845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c678cb)) (.fork (leaf 0xee1a433827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045c8a1)) (.fork (leaf 0xf21642a849) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2c45688d) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xbe15c29847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x14624c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1c61ac32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc60881)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11b806)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea15422815) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344678cd)) (.fork (leaf 0xd219c32849) (leaf 0x130830))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1941a825)) (.fork (leaf 0x1c629451883) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c698cb)) (.fork (leaf 0xde19c2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x133836))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d81b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1181df)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc05792f0)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc598a3)) (.fork (leaf 0xae15429813) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12620c09803)) (.fork (leaf 0x1422744d81d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21642b849) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744680d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1021842c851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb255d2b8)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xea1642a845) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43a859) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xee19c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631c61883)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae15c29817) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0xf61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe619c31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba56d236)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16a2cc52835)) (.fork (leaf 0xba15429815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x118a2f)) (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1ae1642b847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd619431843) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x110197) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1742a815) (leaf 0xce595242))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d875) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19416825)) (.fork (leaf 0x14e29451883) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde1ac2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b434865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x79072)) (.fork (leaf 0x1b62744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6785f)) (.fork (leaf 0x1ea1d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbf57723a)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62dc59893)) (.fork (leaf 0xe615c29843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1422744a81d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b21642b849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x134838))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1722dc54839)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f861) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xe619c32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb4561234)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1aa1d42c855) (leaf 0x121812))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1be35c678c7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc3582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x5702e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbd5732e4)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1aa15429815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239462865)) (.fork (leaf 0xee19c2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c64859)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2c45682d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xae14c23817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de33c5786f)) (.fork (leaf 0x18628c41803) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xde1b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e478881)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb8569236)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1aa15422815) (leaf 0x122894))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x1c62ac51883) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744888d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa34c62855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1b432845) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc157b2f4)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d8c1ed435387be2bc21a7c1d70c590d3618e82ea8693075c24f862c868f23641a2c8b111f90d0e57589e10df21c621a0c4cd0af90cfe1ca839103350cf657881a70656230c499408d8a121444046853b033d0cee57781890b620872193c399064d0ce655a8830866f2a945424335846a0baa199c48308fe067a198c20115dd0cbe5608a9b14ae2b4a196caf715162ef4543432b927a24dc0d343298e3a2baa193c39703350c7e2ef8411081e066a18dc93115e10c3e1f283eb033d0c367d88fc0845b08b46fc430b845a37da184c22d1be90c1e1168df2860708b46f840eb81d63402180c0eb19fd0bfe0758cfc85fb03ac67d42fb81d633e20efc1df19e50bde0ef8cee85e7077c67642dd83be33aa166c1df19d107be0f78cce858f07bc66642c583de332a15fc1ef19910aee0f78cc6856f002c65f42b3846631aa157c23318d10ab61198c66855708cc63242a583f6317214dc0e9188d0a660748c44844b089461a4297844a30ca113c227184d09161138c2483eb305c12281f518110a4e1228c0484ff2b94365427795e6271c5da89ca84e72a94364881e84cb02cc130c4b70235096e1c9858084af2bcc4b789f11389095657787d917221f5a126caf10b5e0ddc1eb42478fb61d3c3d640818102066a116cded000237ba111c83d107e210442181a7129e254c581421d83fa2bba0fbc11b006a04820f8cc3d014630fa0f7ccc3039633120efcce519ce062e3b1818b15dd07760758d231a4a34446898d0d19fe33c466d81bf99a22ce466941b39a063414087c1b3037e2bb43c08aee81d733d40e78cf68017002c64d8caa8017091c075823318da07ec62f822d1896089461d810f03be07bc0f881f703ba002c7df8fbd1795002e0058bd883bb07745f341f7843a2fc20f8c1f717fd07be0f88c0e83bf077c60f410f844630b2075c23303f603a411282271902320c6378c7118d6316c62e8c4d188e30d4613810f03ea07bc6038c0918062fdc0758bf4821f305c0878c10848f325c6424245848a2fcc0e38bf4848b07bc5fb423398c2073463141fb81d208b462440e9846609140fd81f503de306460d8c13180e30246018bf701d22fd2122c227185108ce1128c36845b08b41138223185508b61128c38844f30840018c22844b30bc0e48c308447077c0fd8c1c83bf07c40ef8c0c83e307dc0f88bfc83ef08740fb8bee843b08741118fbd1f762f22111c00b17ad08760ee8be483f7077c0fa8c0a83bf07c40ef8bfa83e307dc0f88bec83ef07dc0fd8fbb1f722f1a0fdc00b17a907de0ee8be283eb077c0f78bf883bf07c40ef8bea83e307c40fa8fb91f6e2f120fac00b17a507c60ee8be083df077c5f481ef03e23ed47d98bc083e3002c5e741ef83ba2f720efc1df03de3edc7da8bc283df002c5e841df97be07765738bda80172b8c5e6400980122e2400541db80122e1c00541d780122e1400541d580122e0c00541d180122ddc005400780122d640054005800a2c4c00341cf800a2c4400341cd800a2c3c0034003800a2c34003400180022c2c00141cb80022c2400141c980022c1c00141c780022c1400141a795d22b9457f419f95ce2b8c57e419d95ca2ba457d419b95c62b9c57c419980162b6c0044197957a002a0cacabb0015064e55c800a83232984005418f9406002a0c6c9ff0015060e468800682fb233400341799196001a0bbc8c7000d05ce455800282c322a4001415b914a000a0acc8a30005055e450800282ab227400541539136002a0a8c8990015053e3bb8006829b1dd4003414b8ee6001a0a4c771000d051e3b78006828b1db400341438ece001a098c765000d04be3a08002825b1cfc001412b8e76000a094c7390005044e39b800282231bb4003410d8dd6001a085c6e9000d0416373800682031b9400340ff8dc6001a07ec6e1000d03ee36f800681f31b7400340f78db6001a07ac6a9000503ce351800681e31a8400340ef8d3e001a076c697000d03ae338800281d319bc00140e7800e19b400240e5800e19ac00240e3800e19a400240e1800e199c00240df8006197c00040d78006197400040d58006196c00040d38006196400040d18006195c00040cf8006195400040cd8c960022064c6470011031e31f8008818b18ec00440c38c720022060c5cb001102fe2648008817b131400440bb8982002205cc38d000902de1c48004814f0e0400240a586fe0012050c37d000902761a2800081370cec0004097866a002204ac19f0009024e0ce80048123066c002408d83320012045c197000902260ca8004810f064c002408583220012041c18f000902060ac800080ff055c000407d829e000203dc0c9000901e6063800480ef0314002407581820012039c0bf000901c605e800480df02ec002406d81720012035c0b7000901a6046800080ab021c0004053810a0002027c07f0009013603e8004809701ec002404980f20012022c0770009010e03a8004807f01cc002403d80e2001201ac06f000900c60368004805f00c4000402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2bb40c788811112221c1718243107620c4559819307ca23fc46c891d123606743bd87ce831f2bac1e68aed0e322bcc46d89bf11fe24444898364828f008c01480b5070202cc593802500860f1408f824d06420c4412f8369004a008c013803b008600dc5768aeb014600a41e6811f112a012400181c7002211ac22c8ab506720d4c419880f101a1fec408819d05c625d446288d9111209b44ca8717031e04340cb81530e661cd433088591362215c07387db028e26bc3d288b1079d0da60128023004e00ec021803715da2bac0148039079a047c44a827106d22204444888705c6090c41d88311566064c1f288ff11b62bca1b4c029004e00e401b8aed038e0094011803b00862bac05183cd023e22541388049001a1c5c1e3836907462bca1b4c271079a09ec57988db11fa23fc49c83df033a20343a2837b1075094e57b8af307d60fbc129835308d2117c1f8436780722bac57989e1006e2bb4021803b0046009446d811f112a0c741b3838911fe0dac3c7879704a90d9e1ff8af30072236c57589e1006e2bb401d8003004e00a438b810b06fa292c52b83410b660d9c3c883c286cf2bac57989e10e2e0ffc0a9810b11b6071c1b48367120627bc4fa8387160622bc42681a686fb23fc1be83c687ff20ec5d3883287e309042f985e484a72bac1e3871715ee236c47f893707d220ec30884dd04a617c42f343ef9112090417143eb94b213542bc43e98216051c0d343d395d61c5c1e3810b028e0cac1e9436586ca1f3a1f3caf308d627c41a943e5927224ec58143df899a22d41eac5770af2168c2c583830a1617e4216843709962c021e9c1a7117223ea1e7ca59115a136c2bc43cd93c22bca1e5c88906690f2657683c70e921d3c0ce81a711be22bc47e43c795da1e9c5d087a4878b028c01b8aed00760dfc57943c38f3209521e0c5390a7e3e3c7988f951e663e747a08fa71e9e3ebc7ac830d1ec63eb47b58fa51ef23e6c7c48f9282fb043419581a702fa23ea1dfcaad15622c0a1dbc8c512550ed62868b5f0a1d09c652c834116fa15e211dcaf7047609c21d8c17d034d0e2e578892d176224aa1c0c04300460094577831d164e047a1bfcaeb10f20d0a1bec14706550d0652c834082972bb43d288ff02960caa140cb9d04f71d2c0ce88d9116623f2138c5f30bcd097e0218cad190a00946378023182207d4113822503e2310c01d8c03052630541228297188231541568c75191602d46278c51055631cc6448ca119660afc05180451a76009c68182b703de0a6c15282b318fa324c62c82af18f2323c6548cbb058e338c0ef80eb1a1e329465b82c519c2077401b8d1105ee0c046868d1f1a72353401c8e43009239b400d8e27005238d4141827b04be09c41408d671b7235446c78d631aee05d46698cdb05e60bfc6858cd71a360b7469b82fd1a9234246af8d171ae634cc6c68d451b42356c6b78d891b3a36dc6e3837d15de349c6968d411aae35ac6c28d991b6637146ec80b31af635fc6ca8daf1b8637546f5822d06fe2e7c6e58dd11bce0c2c707838b1b4a0b8c1758311064236a408b8ddb1b7e326c6f18dcf193a0c246f08cb11c160c1c15d8e251c0e33547198e21059a390471882fb1ca638fc6838e4f1a2a39ac6958e7f1a7e35546b48d7d1b26369c6de8dcd1bbe0c0c7018e1d1c5e38f47258e671cf63a5c01c8aeb006e2bb401480270076028c011804906c22bcc4f08edf11b63b347748fa91e421d843af8f751c8639b400d8e270086005c71a81c7001a18d431786331f323e8457b8f6907223aac1d1819d12f23a144e782771d2227d41d289ef1d52292c52b8a5114b23bdc75b8f611e7e3c447a584cd1e0215f42d785b30b46395c7ab83851cc237f44818e771bfe0cac4858e8d1c32384c7528e2d1c2a3acc71d8e2b1d96391c71c8ed91cba39147738e731cb63bcc7448e711dfe3a847438f0b1d5e3a7478e8ec71d5a3cac76a8ec31dca3b447788ee31dfa3bbc7848efb1e323c1c7938f151e7a3c947a38f391ea63d0c7ae8f511ece3d6c7b88f651efe3db47bd8f8d075a2c0c39188810e2d0dfe1be8aef01660dfc44a8117006e2bb40ba828104be09ec05a8aeb014600e402180490076009c0148023004a071c1c082e306220c8431a862f0c662bcc1b08af713c2236c1b389f113ea27bc1b5890311fe292c52b8a5114b213341c4857d070e168c1c243ad83ae2abc7c78f8507533e547c38f9d1f260e9e7d38f9b1f5e3e947d6830c874b2bdc3af8aed11fa23fc49c893b06560e34440888702b61c145818aaf10a2065654681950ddd0e8e4bd880f0de61ad21cac52f16ca14c21c8caf312de27c44e7438d95da1e9c3d987a487172bb4575887906862bca1c4c7930f3a09521c3caeb0e321c5c379819d101a20ec418815303262c0a1c2c8b50a220e0e29c85170a2a2c0423e8479082e132a1b5caef06d60d9a1c0caeb01462bb443c834315e50dfe01b8aed04be09ec57580a30076009c01282eb10f20d0c579437d806e2bb412f827b15d6028c01d8027004a0d3443c834315e50dee085832a86d724441b4436795e6071c00789c9139e1bcc4bc819d101a1dec1b3436995e62bbc0e3800f06ca1f3c48989c9139e1bcc4bc819d101a0d9e4188a730e850d965798aef0ef62e843e889131392273c379836392f206721b0caf106a6)) (q (ReplayFast.packedGroup 6 0x3c6479d8f271e8e3cdc7a98f431eba3d447b38f5b1ee23d947bf8f6d1ef63e341c383ad1f3a0f947d38ad3153a3ebc18681751f5a142c7d285151f363e0c217cf87083d0f4e01d803715da0dfc5794129878e0f4c1a3819d0ec204a441d442d863a047a214cb710bcd109e26a85e0829723fc49b83e902951096012802300862c9c577831d023d108e37c8acb11b62722210caf10b6e0f6a1c3c3871f29107e1c38f92883b236c5784419958a2b5a20bcaed0f6a1efc3d7423b899e08ea20ac5f10bd1104e2f48b510bbd0a5657687b50f7e1ea2145c6bd0791044e0ba811307fe08d414a8603051510461728b4f05c1103e2668576828b2bb43d481450f4d10367a88f871eb63dec7b28f6c83073dd43048f76829305245764105820a060c0d3413182622bb2205cd7f081505362f885e2829305340a487a48817365412f43b1871a0d1c45a8603088d060e1d8818311f50fc637c88db0e3623fc07f832a84772bdc309823a87d711245af844a84bf0e1c6da8db11b8e37146eb8dd31bd23794116830b1c1a38247118e1f1c6638c47208dad1c7e394c6e18e4f1b5239a46e88e651b7e39fc6f18e7b1b9e0c2474b8de11c0a3a9c1838e1b1d6e38047178ec91c2e38f476c8e2d1c963b9c71d8e611de6391c73b8eff1cba3a4c7858e731d463c747478eb31e563a7c7628f3b1d5e3b547a38ec11dca3d4c7688ef11eba3b8c77e8f671dde3c2477d8f191e0e3c9c78a8f371e4a3d0c7998f511e823d6c7a78f651eb23dcc7b18f7f1ede097a1d8c10507610f9e57687db0e8a1eba1efcaef0b6e0cc21eac7dd0fc22c0a1e2c1d507890f3e797853f1e610f162c285370b4617321e1cf750c0a3dda1e0ca5f0aed0ea649a8b911265044619583e50222043400387dd113d0e96486891911fd0e3647e8bb111f50e1e7c781d71f21050e57787d10f1a1f3a098c13102861e921c2c93b149623fa1c1c3ff1062064c1bdcab316050dae407880d0339097e7c58f7b075107767a58a591e99051e3798718822f01240148023070e00ec01c803715da2bac05181170c663da457b8147008a34ec0138d03008632b415b81ef004a31bc0118c1103ea089c112829b054a0acc63e8c85192607c46218c59055e31e46478ca919760b1c67181df01d6343c6018293182a091414b8c4118aa0ab463a8c8b194a32dc1628ce103ba344417b83011a1a347c69c8d4d016a313c62882ab18e632246508cb3057e337417982ff1a16346c69b8d491aca097c6688cd705ba0bf46848d171a6635146b08d791c86006c7138049002e00a471a81c7001a2c9c08f8b25019235ec64d8d8b193a32c415d8cd5059a0bec6838d151a5e35046ae8d751b0e368c1b588950ec2372c5798ecd13c20dfc46d8acd074636941c8819d063a0c4431782c9057a36d44bc8d271bb635446dc8dc7139e09dc6958d571bae27bc4fa8d3f1ae237a46aa8d83045a35b46cf8d7f1b62366c6e28dad1ba6370c6f28dd10616378c70783091c1638947198e411ca60dec44088870702292c5288a590f261e741a08b030b66168c5be8aaf0fa6244c481815b070a1814546437b9dee3a146ed8eab038e1d840ce8dcb0ebe3ea47748aeb014600dc5768039009239b400d8e27008600ec00180291c6a009c0088717071a295c5288a590682168c5be838311e60cac48588ad0e46043408583e503ae2abc41b8a6b06f62afa1c1c903116a0e0c286438d9f421d840ce8f991dbe3c843af8aed1c863d341c6817d068e23f447f827b1d7a3a6445788b502b6055c49d832b122a244478883e91bf63c0c7098f610e46395c7ab84cd1b22381470f8e691e7e365470d8e311cfe36a47178e3f1d2a36fc71e8e4f1d4e373c7258e651d6e37847308e7b1d920c1c73b8e911db238047468ea31dce385c74f8eb31de638b47578ec51dfe38ec7608ed51e16391c7688ee51e3a39747718ef11e5639cc7778efd1d123bec7848e9b1e0e3c647568f151e4e3afc7928f3d1d9e3ce47a38ee11e863d4c7768f511eba3be47ad8f671e0a3d947b88f131eda3c8c7c08f351e823d3c7ac8f631ed63df47c683ad07ca2b4c54e8f750782142a1c3cb2706c10e0657688ff074a2444489878f0f2e1f4a1bdc53f07690dae18e8aee86d318d4103caf311b60e420cbc7610339045e02480290046045c5938360822f0da40a38027008600940118aeb007600dc05a825f01462bb401c80490052071c00680b3032e045c1e68207063a0c44190832315de1d843af827106d62224171824315e60e8c46d819d11fa23fc459815902ae24e4195825307bd0dae05a8197022e051c0e38029004e00ec01c803715d6028c18e8aef0ec22bb4138875f06420c441e6825f008601240018023001a1c5c1c6817d15e60e8c46d819d04f623f447f88b5127213341b583e707a90dae0ab815907be2ad44ca436995ee13742f8826d8c2210142f44253956a0f9c41b81111329081e576837f15e5065e0218023004a2c9c08f418f840e2bba0a3c0b5014600a4011838101662c9c0a386330c6a2bdc1b3824c828f2c9c05983c5070202d457580a3006e2bb401c8043009200ec00180270052008c01283cd023e225412983c5004a008c013803b008600dc5768aeb01462c9c0148039023e0c741c080b3112a02d40e3800d049a09c40a3818f07462bca0c7caeb079a) (q (ReplayFast.packedGroup 6 0x1c5a1e9caf313c2108a1e6c043004a008c08983a515dd0ec646d84190761063e577818f167a0cc21d8c3e511fd0e9618e812486fb15dc5bd857a86c316bc207428b9ebe07547b04253804a044c02180230305064e5a982e283070c64092412991b6273208bcebb090a3af2089c0490052008c59383610252011469d80371a22009c6818043195a0adc0f7802518de008c60881f5044e089414d82a5056631f46428c9303e2310c62c82af18f2323c6548cbb058e338c0ef80eb1a1e348c01d8c03052630541228297188231541568c751916329465b82c519c20bdc1808d0d1a3e34e46a680b5189e31441558c731912328465982bf19ba0bcc17f8d0b1a3634dc6a48d65022e10945938aed0072006c7138049000600a40e38113004a008c0218b270749044e13883d315d60f3457988db11fe24e457683850326104444a80b502262204444888705c6090c1c1875f065604041d38836822702d45758193082222545768dcb1b4a0f341c68d7b1f2e07746888d3b1a0638d46dd83c704a6359c0ba8d7719a2362c66b82dd05fa342468b8d331a8a35846b98d871b460a2c74c8af311b623fc1c28f6106fa36441ff811303161d7c082832b1d7a1adc13d819d1e2222d41e78603099a0f141e085090a163d5c2c58539075a3e841c688b51bf6055c709815b1e063c840c18edf1dd2390c6568e6d06420c741888c9b1f52349c6ed8c9d1a5a32c46a082bb1aba33546b782cd1b060bec6cf8d071a2a34ac69f8d591ad635fc6cd8d95160211f41d8845f08c6119c76685291f063aac2d78e571e7e097a1e9caf7048217d4267861107a50fbe44a811e87a710142f143a7955e2acc1f2437d82020df2145c38d0d8a0a2a1d2cb25023d0a2e35f8347117206743a281a684a70f34361828b15e5064e57583cd15da21e43be814507e22bca094c029164e012401183610052009c01b8aed04e2011469d80371a22009c6818043195a0adc0f7802518de008c60881f5044e089414d82a5056631f46428c9315d607c46218c59055e31e46478ca919760b1c67181df01d6343c691803b18060a4c60a8245052e310462a82ad18ea322c6528cb7058a338417b83011a1a347c69c8d4d038e000c0148039164e10941e9842d1a4e34d46a48d65079a0e34576811f164a22546e58d7b1b4a3ba408b8e43009239b400d8e271c6a003405a83210622313c64d8fa91bb6314464f82ab196631cc15f8c8919ba32741798cb105fe0aec6858cd91a360b7469882fd1a8a34246b08d171af234b46c58d411aba35d46c38da31b6a04a444088831112221c1f78d671b720b8c57b8f691ade371c1218d831bae354c6cf8de91aae36c41168d6b1b8a35fc6e98d9b1bca36b41858dc31c1e37446f183091c1638947198e411ca62bcc46d83a311fe0e1449c893707061d843af819d034e056445a88b3068e055c1298e851bf63c4474c8e131d5638143018433099a0f1470f8e311c7e393c7358e7f1d2a3a9c1d2845f08a2118c7668ebb03250e962238445090211f458080c70af104a609485f1099e101430882410bd50ce674a8ea683270eb41e78f211dbe3adc7648ed91dce3bcc77f8e6d1c8638d47088e1b1c5e38f47258e671cf63a447518eb31d8a3b547728ef11dfa3c3478e8f2b1e763e0c7d18f9703ba13341e083c51e023d5c7af8f0903263c640c58f270a523cdc2d78f491cae3d4c7308f5d1cee3d9c7468f711d3e3dfc7578f8b1d820e1c7688f9d1dc63e9c7778faf1df60c347838fad1e2a3e947928f9b1e66107c7a2840c83270eb47ab8fa31dbe077472183ff067220c40a181931d562adc55983a507ca114475b8f831c2623fc75d8ec91c36247c76c8e2f1e7e395c7738e3d1cca3bcc7258e7b1dfe39847488f0b1cee3a8c78e8e8d1d663cac74f8ec51e763abc76a8f471d823b947a98ed11de23d747718efd1ece3bbc7848f711df63c647838f271e2a3cdc7928f431e663d447a08f5b1e9e3d947ac8f6d1ec63e047b58f8b1efa0e9a219cf750c0e3dda1d3c3871f0e3e7420f83a687d3056c0ce426d8be2135413643ad9dea074477b412995ee0f4c6d28025004600a4013803b008600e401b8aed164e047c5928d7b008a34ec6888d03195a0adc0f78c8518de2bac0f88299054a0acc63e8c93182207d41138225188631641578c79191e32a465d82c719c6077c0758d0f1a46300c1498c15048a0a5c6208c55055a31d46458ca5196e0b1467082f70602343468f8d391a9a071c0018425085a349c69a8d491aca326c64f8cb3057e337417982ff1a16346c6988d451ac235e46c580b5189e31441558c731912327465882bb19b20b7417e8d091a2e34b46a08d5d1aea361c6d18db50622376c1908fa90646372c1e6838d1dd2390c0248e6d1c6a006c713800d1b761c6438b83c71b8e375c6f4822d15e6236c1d188ff070a04a413d89371ec23a641f483c306be36441ff8dfb1b3a1d843af82951c1a36c4790819d02fa069c6e2815902ae056c75e87231ba63a147098de51c460c2c7198e091c82387c7298e311c7e393c7358e7f1d2a3a9c78184cd07823d5c26683cf12723bdc7888f6915ee3b7c7cb81dd1e7e15dc2bc85af0b16395c1c58fa11cca27c44fa89bf1cf63aac7668e911d6e3a8c7648eb31db23b147738ed51de63b9477f8ef11e163bf478e8f091e56) (ReplayFast.packedGroup 6 0x375c6f4822d1b6237146e98de50616383c6bd8e4312f203dc742875f1e42053c0808d911b3236b46e18dd11bc60c247058e251c6639047298e691cfe3a540ab828b075a3b7c7d181dd1c86056c0b08dfd1206384c7028e1f1c3638c47178e3f1c7a393c7258e651cc239ec73b8e911d1a3aa47528eb71d663b2c76c8ee71de63bfc7858f1d1e563cec7a38f531eba3d9c7b88f7f1f160e1c7ce8fa71f5e0c347d68fa51f36107c7c38f7b1eda3d947ad8f511e863cdc7938f191e123bf47788ee51daa3b1475d8ebd135a04420abc17702ae242c481417785160eb45768a5107863d5c72b8f991e223cfc52b8fa303ba384c45688f3116a22c418d8dfb1d32105c1d28d6b1afe365408b825e81ef03dc1ff827b029d054e0cb836b15d60ffc1c187dd02a6095438d877b068d050e5758af313c2273c0a4817706c503ee01280230086044c575803715da0334091842507de10b405a80390076005c0e3800d0c6618d457989e10782236c47f80fb06ce27d4488891302861d7c3b0832b07e206744bc82770e120e021b3c0fb15d6033401280230086044c091811f164a109457980390782236c4f08635016a00ec0e389cf029227240828709033a1d841b3436595e61bcc4bd89c6868f1bcc0ce427b909a211c581414f8656069c457890281f7008c01480490072033408980250086048c08f8b25084a02d41f78037030618d46bd80451a7634440138d03195a31bc60881f5044e089414d82a5056631f46428c9303e2310c62c82af18f2323c6548cbb058e00ec6018293182a091414b8c4118aa0ab463a8c8b194a32dc1628ce105ee0c046868d1f1936327c65982bf19ba0bcc17f8d0b1a3634dc6a48c4f18a20aac6398c89193a32c415d8cd905ba0bf46848d171a6635146b082c91aa2356c6ba8d87085a349c6968d411aae35c46c18d9f056e07bc67181df01d6343c6918d391a9a35946bc8d8b1b460af46dc82cf1b4a0c446ed80c91f523ba4736801b1c4e000c71a814f05160eb41e38aeb15da2bcc4f08edf0c5e3e8431a8f991d9a18cc6e58d7b03ba390c0e3800d15e2395c1b488db071a3aac47f890b1222244c7098f5706ca04c479080fb1d7a094c3b0832b07e2040413d819d1b223c444bc8347116a056c6cc83cf1d3237ec78183c3074a35ac79f840a829f00dc01280230086044c0918425023e2c941f78039009200ec0018029038e060c5758af313c22bc446d89cf029205dc0a743c18046044c014824c874b359c40b881d1509094e7c186211f09060e2d78252822700dc01c8113164e0334021803b0006008c01281c7024a0e940c183230c6a12ec5758af313c22bbc57684b715e2236c4e7814912f206743b0838902ef1d84576877b15e20f9c07b832b034e240c0bb83a8876316bc2be438b90a22c0a089c113096e2bc2089c1c7004a008c01d8043007200dc57580cd164e0e94577811301fa18d457989e113ee236c4e78149029d044e01c803715da071c01280230076010c57580cd164e0e945778125022600940118043164e060a089c89515e627844fb8acd11b60e1447f89cf029224e41958105033a0dac3bd876104aa1f7407b888707060dec5ca883881ef2bac08083ff01ee03e438b40cd8086008c0128113019a048a153c32b11fd0a561ed8af084e335046ab426d9b1e0a9c6c8425386ee0f8a066c0cd04da2bda0bec4dd02e716bc2bb4159899e10520a7c19d020b05640b988fc81f72bac082817d0e2d0336089803700722bac0218049008a00ec00c80270052008c01281c704a60f34066875f15da1f6c1d28125096e12e425884bb112a2bcc57889e111b609543bd831104e20e340a4819d12f222cc45a80fb15e6278446d8aed04e223fc49c838d070a25e445988b5139e2b0426683c506f615e4440858b078e2c043a985390bf2142a07dc9cf01f62b0426683c5078215e42c58b0103ae14e42fc83b10a16211c3a9877882932bcc379897b139903f657687db0ef61d143d540fb95da05240a78879111220e440882e2819b00dc5768027005209c414583ad04a635ec0228d3b006e34440138d03008632b415b81ef004a31bc0118c1103ea089c112829b054a0acc63e8c8519262bac0f88c4318b20abc63c8c8f195232ec1638ce303be03ac6878d230076300c1498c15048a0a5c6208c55055a31d46458ca5196e0b1467082f70602343468f8d391a9a044c6268c51055631cc6448ca119660afc66e82f305fe342c68d8d371a92359464d8c9d19620aec66c82dd05fa342468b8d331a8a35846bc8d8b079a049444a8dcb019a3ea47cb803915da077472180491cda006c71380291c6a071c1d28d271a5a35046ae8d751b0e368c25b84bb15e2395c5798ecd1dd6278446d8edf071a0e1447f893906560f4c6d283111bb60a5436880fb01fa1b3c07c80f71d56364475e87171b3a22044418889110e359c6dc82e31f460dec6b782431f0a360c6a988391b32355c3b08d6b1e4206746bf83471166056c0ab88b51b2a3a647888f031c2637ec1e183cf099a0f0479f8f5704bd0a560e38025004e00ec01c803715da2bc457589e111b623fc49c8385005200341f8829511022224443837b05c6090c41b8851160629741d8429595e20e3408083ff052a1d840ce8157099a0f041c5437b955e0dea1f8c6b707450406575810b0202)))) (q (q (ReplayFast.packedGroup 6 0x52e504874d1006128a085c10b02950c7e57b8617063d0206566857b0b020714040436985ea05c4147436780020da20aec1cb09a6059c0ae419595da1f7c1b34067854205ac0ca806681ef2bdc20285f101ee2d542f441438a7a050a278c1cb036e06140ae43cb90f20f2a1d1c1c90745091e1238aec87370e4c1cd825715e113be57b8aa1140e2a12276c47516ca11da100c0d9039202bc203823f0401079e23c8b2708e506860e7853d02fe082c0b681a083cb2bb40f28b3503cd0ea61d48af08197073406544eb8bce2bda274c5df15ed139e3d78aec89cb000445644db800a235a265c71915d5132638b8aea898f1c6c575434b80020d2a262c0b515d21b52261c93515e113064978af0897f273c57944b5938e2bca259c9c915e512b60e5815c83a3074426544ab839e1de2047c1c9011d12a60e380328407080c57744a7939a2bca1c7c005071d07560ea85cc83ff07fc57741eb83d62bb2252c1e515d907860f08aec83d307a457644a383961d0a24fc9c515e50f661ec8af0893b1eac576449b8f4a2bb224bc7ad15d9124e3d38aec8923076c56943e187c22bc21ebc3d715e112365438af689172a2c57b448795062bda242ca8d15ed11ae5448af688cf2a1457b42c58bc22bda156c1c90d69089e16282ad190a32e464d8c9f1916089c63780dd18e10ab664d82ac85db0c6417641e383c62bb2232caf313b61be413b4463873a0e7c0cd4461864a017408d445f9a761f8c69e445d89b2066a004c0090c62193222dc1c711ba1a4433a441988323052156c2ad19450f0e1e18f7e88b30f0c7bd41f183e231021d2c3a518a10a361468b3b052102560b78095051d0fb673683ed1cdd115e6c788451b2111562c785b3099a15fa229cebb13363af2228c32309760472227caf313c2009c4e388e103391116481868915d5110e0ab89c688831fa411881a7087b00140cf443b9b960c8c6e444399b3a363c5ab8d90886f39b449f8e6e886700042018368884b13842d8842286c70cac1b181a6840b081457744238afe2da42bb442186ba180c284441f86b214ec286441383620bd417443dd8b6e06a42c142af88262bda14dc1b105c50a661ee8af0846716ec14d41fb838e19d20f7c5390769077e4b28961033906fe08f8b27024903ae240847d160103a673683fd1cdd002e0df841f01d6077c1128ce303de0abc14c800b01d207ec1198cbf198232142108c71195e30fc3818aea8843311462e842118de32b40818c4c884331ac62b8c6918fe324c64d8ca685330a6463c8c85191d0abe64282af192632a40058cc0883f06cc68741bf9a4a348c20f8d11037e344a20fc22519be0bdc18082c783663432112c2c7083e0ab46548225055e325220fccbd055a326c65142ad844a323c642422783ea31d2112c1f5053231ea0fac2ad083e10841128227083207d2210c1f11885107e1d28c52883330440328c12882f376c0038ddc882b389c0028e28881f2bcc71a81571c6d103677584bb1dd1102e7a585911e990f9e7d081db1f450ace7d480091f550abe14c8c7f05660e940fd8c5a85330abc1f381f105310f9e1d28c5687b7384c1bc8e10879b133404643c595de16c41e0833302fe082c10243c195de083c02b8330874b313405a8c4e874332b4657872d0e4e069a100c099011d07f657781fd010608021c4c68513c20e321c1c4d706aa144a1c0c9e10d0a237c47e436986e20e741a543678cfe1eba1b1c8b912090d1e420883f06550af6361881e856f3cbc2a98f3084b716bc12d42a58bca2bda052c46f014a11d214dc3770a5109ee3d48aec84bf2bc425b825380be0f5a0eec96715e5065e38f8aea832b2c8c1474067854205ac148406580ce019457741778b1e135c28441618a7614f40cf415b929a255c0d3415791ce0e845784085810a0254297415393962bca0a7c2a3033d053657989cd1736273a0a1c16d0769044e1d0857c822315fc5b58578820b14f40b6850e82030dbc29d80fb8a662cf429640f7880a0532066c9ef13ea2c0a033c0670d262bc2064c72f0e622c0a050caef15e210842db83df07ae07f40508083033d00ee4bd83628023004457b8633019900e646f819c804f2bcc4bc8026806f2bcc082802791be271a008c1131dd203340228d3b006e34440138d03008632b415b81ef004a31bc0118c1103ea089c112829b054a0acc63e8c8519262bac0f88c4318b20abc63c8c8f195232ec1638ce303be03ac6878d230076300c1498c15048a0a5c6208c55055a31d46458ca5196e0b1467082f70602343468f8d391a9a2bb401c80491cda006c7138003002e00a471a81c71936047c0918c9f01922c9421280b519663ea46bd8c4f057e0fbc6288cdd05560bcc63982ff1912342c64e8d1b196234dc15d8d4919b2359416e82fd1a12345c6998d451ac235e46c5842d06220b3c15e82c91a4e376c6d28db91aa234b46ad8d411aea355c6c38d711b46360c6cf80fb1496295c319863507822bcc46d89e10682060c52f8365002222041c487930f3a1d7c3b087d3033a25e40a78277139e1c2438289ef13ea244c1bd8b03120621440ad819480232bac57988db13c20d940e3839104a62bb42668f011d560f3c7668a57149600440a189ef02a627d44f78aed14a20f0c7ab8e5715d6278476f88db1f323da47888f3f14ae292c6e58db51b8e) (q (ReplayFast.packedGroup 6 0x16bc294415995ee18440ac4693948e29140d345c38416170a346c36f08fe079a345cab50c4211e2343c903120a1a242c881e28cef06f418e84108ceb2bb45288757078d05e647f817911f919ce3448685095206bc576434b86e60d2a338c041095119be0b083948cdb06c42c785788127024c0cf425595de1f6c3af82548c7b0cac31e466b8656069c45d89048c7718ec4824643927a190a334c3f3033d199e57687db0e9e091c5c784e68b0b16145804627862e189a332c7db034d198e1e78f368cc33c94799465f9a76088469e465d82fe14f41ca465b9b1e213c6c846599d3e3abc76041f5990a07d232bce4b1cc1195669d87ed1a7909ce44182728ca73cbc5238f30842734ec1098d3c892b3aec24a8ebc8a5b14b45b185308ca3026c284464f8166046a326cd671add192e6c788531b2119260b8850e8c8f0c4419086228c8b0924125819a898308f411f819a86372bc42608baf0635190e3418a590c1d190669d87e51a79189679083cf0b323c9c79b86248c7f37ec1af8dfc8c4714e4311462d907a18b231ec1a706c622e431dcb8f120518e6251819c8c6f0c7408d462d90862c0a315ceb31d8918a618e8627837a0b82261caf10656069c46184c28c4b141420683870a460b1c21783008c4714dc58046179082069a30ac77b0efe0672309cd6f1b05183e47f8bab1201179e2d885e68c172bac34088ff01de03cc5c981968c131af4156460585c22d0c17346018ebe20fc41c45f9836217de2c781108bdf2bdc12085f5058917b63428a5111f917a657589e70d0a2bac36488830995179e0de85768bcb06f42db85768bc721e42ef40ef81e603bc26345e18ba221b22efc77d10d9177657684a5166e07aa2edc35b08fe11321f2c32b109a0f922ecc67b03f517563c487870339174e0d6819a8ba31e143c1819c8b9f19f40fd45cd89a613440cd45cb82ca17260c284ac89cb22cc272421b8c0a17c42354215842a086c19945c79542119a22ec4d708b917160b8859d06ba10845bc850686a30d441a5415982b22bda2e1c16d03d117061aa834a8b7f082c10783328b7b082c107819e8b7305940f145b5940e28240ce43e587ca211c19545ab940e16a646284e48b4f045c762425b8b1a133412d432f8a72183429941db93be076c442832e8b4b187c0c38528860f3c1477083068b433afc76745039d363ac2280ce9b1d5913fe7398e88852f0a5c72e44fd9c8e397220bce471cc5103e20b840e89f336546d444f79b2a36ba220c2cd1afd10ee6b58d7e882b35ac6c242bb8576355a0d9c1b31a65102e68b8d3287e306cc69643db9a2e34b2181c2dd087639d216ec297082a397a14bc3db052e0b741818e0287b70f6c724429787e20a5c2818dc087e30cfc2808daa867f0bec27f8d9685f70b3427e8d80859b0b3427c8d6c859b0aec27b8d588577071c17d8d42838f06cc1668d2e83670aec0d98d188067003c00681c700be0cfc01943e78fca08a422041c983921b3c1f843c3910a076c4f28a5715522b4a122cad10dad07d60fa8c9f048a102c65a42bb83ea0aec1f38ca085170a2c1e1454185161502282c5050a81167e7958f3c8b373cb479d45999e563cea2cacf0b1e3d164e7858f1c8b133b6418545879d6e3b2a2baceb91d9115ce75b8ec88adf3a54754456d9cd239fa2b5ce6b1cfd15967358e808ac70bfc729422d9b6a08b22afcdb70459154e6c68da08a97362c6d045499b1a368a2a3cd631aed002e0058d4e8a8b002c6a641f58a8a07d463b454598e63232159cf9905650c067cb82b285ef3e647ce42c79f2e3e72112c2251a6d0a4e1128d34801708940058d38844f0a4c68d42258a8a0b1c18082f7044e08946704545852634822a1c2931a390ace7cd82b2870f3e2c1c343c39ee60f0a2a0cf71078511667b784588a473db422c428b9e920a2a282cf47051510667a28418881b3d0c20c43a59e820e92185cee706150c267728308875b3b8c1d6840d1ddd0eb61d68efa8877396c20ac3db1c890bfe70682fe85fb382417e42f39c0a0bca207ce0105b90f6e181840f082a37fc1ed8e14882b1054715440f881e38e2116cdc704590afe6e282be8557370c15544179b7e0a5a181c5030606105c6de843b1b99105e20b8dde8a07369c280cd9309ff35f427ecd6909f3355427bcd3f05f734ac166c1b31a290aee65982448367102c0d982fb059a335465882ba836706cc683440b993a0f9e6398c8883e3300c0f8430d980207c2159c30d05660f9c7d342b385663eba186c30d08160f9c7d2440b85663eb2145c28b1eba102c7a9428b85163d9a20cc4191eb6102c7a8441985163d921d2c3a51eb2102c7a743a585163d8a185c30b081a3bca185c3ad1dfd0c26184840d1de10c261d68efc860f0c1c2068eec860f0eb477c42ff85fe0c1c1ed8e22860f105471942ff881e390217ec2fd05fe0f6c70f42ff882a38c217ec40f1c7d0bce17982fd07b6386a17ec4151c5d0bce2078e3c85bb0b7417983db1c2d0bce20a8e2c85bb103c71d422d845a0b7421d8dd685bb105c6f442bf86160afc21d8dd2857f105c6f242ab86120aac21d8dd08557105c6f14297860e0a5c21d8dce852f105c6f0429385260bfc1138cdb05e50a4e0d98d0a848b091417e82dd057e335a122c1b31a1107c615583a503e20a5c1228293083113ce7aa85b31ead) (ReplayFast.packedGroup 6 0xd2a1a8c39709be0d4226bc97909c9116e33e845a86cf135c201835506cd172627085c884ff028c13f440b881e102a1d1c6bf0da60e8a39bc40308f51cd631a846a815302a4090412382462cc408e4733954a11aa398cab508d51cbe26f84e1033517562ea886c8e571a0448146fb8df2178e448880b0bc5053657984a7029a0b9437d8aea8e430c9c38fc58d0af10d2e26f834a8e3b3b54184406180c212a2382c2f905de2c02378c50b0a2205d42c884928ddf1fec37746e581b2036c0cd4543917e17b21fdc5430b250fde1fb83fb16011b5e0e382bb04e2084c693415393b6054a092c1211636049235bcec1075b1b5c76883ac885b018c216419795d60ca45c581968ccb1f7c3324651995e04dc65643fb9cda0fec73743f79cde39b41fb85a1886e2bc22c5ce6d16da39ba1fdc93f07f62bc2183c5a1060d00e6470803889d72bdc1628b7309d5147657781bd0e09146e3938aea869f20dc5cf883485430c6409041a18de61af43fc858a825f06ac0d7819a816f02dc0cf4075851201d414740bb9af6115c6c18d9880f32bb434286b6805b16d427182a1039601e457785b1037a2bcc4b78409005a02ec18e83c1078a16c40de84e30b1e15fc31a812f0b1e138c06e8aeb0dba12ec27680ab02e2180c378412f85ea0d3205dcaef0b62163c3638af10402118a016caef0b6206f42c7857f0d8e2bbc2c782c90c6218bc0de80bb041e063c01681a081772bbc2c7812f0b62197405d802d034102ee57989630666067c204834f15de06f42d88331041a0874579896f066610242c786510a3a146c31180bb08f119460b883b4869f027c1f541a182e2180c32884c0825f006c00f83cc80f32bac0b88aef0b6206f4271858f15e61b1c0ab857f0c6a096425d871f05920f0437282a1025e18cc1a781a10e3a01b4578802d04ae02ac090807909da0274260425984b22bca38fc4e315de1b940de82f506991c76577806307be01b42de46e58b6206f42c7857f0c6a2bcc363815715d6127e57986fb0dc9095e579825717320e42150c2a115d50d3e27185b50a760ed2150caef0b6206f4271858f15e600ec2bf86350d8e055c12c8aef063a16c40de83c109c6163c579803b033a000438e857f0c6218d431786330d8e0d3c17a834d048605c40d04259897e2e6424f41a18b1e138c378860704b211ac0d082a1033d1c762d881bd0b1e15fc363802f05aa036438e819a8bf700a4260434f95de0c7425d806d005a018c57889f10156048403b813300f204d427686230e3e18342fd834e8e3f2c041088203030a066c03482f506991c760b385c885431884080414f8542053a38dc5f50bd5162e4b886d305590f36301835b079916162c585848873367c21c8d7b1b051c661b884030b811c5e57588830e2119e606d84a883f71a443bf867903f51c5625d81f68e27196c32581a688b71dfc22d471195d6278434284c68e1f2bcc4b1870d93b612d2385c0d90e1508be16f8da4845708ac1178b008e1702bc04747098daa3c62383c37703cd1c162db821c8e070d5c0cf470196b6112237fc5b10a5114c62d885308dfb1bfc37e819c8de316d40b0850e8b9306e42e446ef956a2a3a376c35b033d1bae0598474852b2bc4577805b0b6e0a5402783de8dd309dc57844e5940e1392101caef04062c6410246e795e61be4372c9e10969139646f84e48dc708ac11780ea8dc300c40df437f864620e20bdcaeb0d0a0dfa0b6c17b035a12b208dc16d0a7a144a036c11f00da046a118caf1086e39da114cd3b1a7a08a4118819e8dbf12dc252c0b308dd02260f1808909491b7657988db13c212ca2f8c17b09590d46201837506a102e605c819e884f2bdc2f884268d4718d431984668d431634210462580ee01cc143458995da05c4186c041035e078a113c30d1a522bbc5768d130426089c6988d4489e713cc31245438d421622183c6a30d420c1a1d2c4f307490eb635083ac881f0c342a1433f8c7e103a179c63f05e507c618681f1067e36ba17ec63f05f9158e31f85628db70c3411341b383e20c340d94225861a089216ec30d0c7e07c416e429783e20c3431f829688830c340f8844085f70c340f882fa860707c4186863f06063a221f8c1f1061a0fc236cc1f1061a0cfc6d442bb861a07c415d41c7861a07c40e341f5861a07c40fa42cd861a07c41668d848a8f002c2a3450589e61412145c4f3051515062798540883313cc20c440d89e610322cac6a30b29164e351859286131a84184430b8d423b6c18546d78d463c1a36ac6a31e1112464f484908d9f061c25641bb833e05841ad850a808b078c02281e8836f06dc0dd819a8d97070c0e2819a8d8f15f45a385808d8b16c40c2821c8d832bb42738b9d04f51aee6c782b91b211ae657b880b156a121a32cce99022e196235bc88309251ad60f8830d038e09c415d845f1a511ace4ed86f709691ac62cb81b10d5f15e45be857a8d5b27c44e8430f861e0db41f046ab95de0c5c354c18904091a9e1f68e610d3f390c725469d9cee39e41f68e4309f915161c38523085e1a7a149c8d911ba0672005c30d0a8a0a4c69386a50d3a002a149c29300151a961098d108d473c042718f02861b33440ba8cd283e307c4575868906191a8676f8edd13d62baa34fcf9f05651a7611382248d3716bc2c1469988be344a34bc3770d2b))) (q (ReplayFast.packedGroup 6 0x3984404481986320cd240bc47904da36623ebc7d715ed205628b85150a7a01c205bcdb1057d013e02780b6902735143f345198a32144a408cc8515d6344c57682710dae190632083a0835706ac31f43e787ce34f2404ce770fd51bf657989d70dfa09da403c3db04e1055e0ab8af283bf2bcc37981de900b3a7c757436393ce0d8a2adc55b1e61200e1388d708fff08d41b4459384e210ea22cce6d1cde164c4a88b02885f116421747fd9cee1fac74f43f39cda0fcc737469d8d3a1faa3fcc2b5000a1c4a23ccd7108f1162657682f50b111f8600283a0861b0c3457644799af602ec6c187e0817336b4155407188f201c405c455d82822c02230c0b308c1156e2ad855d033d0d8e19583628fef1a0447f41cd9e5e073479847db8fb61d4424e47f39d423abc08b8ec0852f0a5c16e84ff0fe30fb472147ef89fa13fa3efc7f70ff20672256c1690959122605581350912032a251c761094519fe57687df0cfe09ea2d4cd2715de0fc43f74545916e16a224ac4190a89123e24a819f1d76123c75e47ef84e21a6436b469d9cb22bc47268e610d3905960b2852a856b363c15a8d908953059425643638c1e1a041b14011802212a23eac29709fd1f1e37b867b09951ef602f86788e1b2bcc4ac89f1094d148e291842e89e71f543e342b985720bfc27946d78faa1ef436b46b58faa1ef435a44ff8e1a13fa0f8c7bd0faa07c22b7c70d0add0ce6386833883671ef40d942978f7a1f5414b44418f7a1f5422042fb8f7a1f5417d43f18f7a0fc236cc7bd0faa1b6215dc7bd0faa0aea0e3c7bd038d07d63de81f484e31f5413842cd8faa1ef416645478faa151a005c7d50016358c6bc438785720e1a217c2b9085d1fae3868e8c8fd31f546af47e78faa356a3f2c70d1d2112a602884a88c2f20fc30b4693808200ca181c167095902a6189813301510b763ea870d0f7a0b7427f84390605151615c85410a8915361368d7a839b15340e686928fc7001c58047e19b36359c21d47558c3e1d523eec60d0c3208323ecc46306c113de27b82aa8e8311ac5df874088e70dd42394035806a012c0c7473395ee258c399454f82e2153a21cce570b16396215ccf830c423e1210bcd890871085610a821701d50ad615c82b5033d1f5e12084ea8fab35441218d528fa739b44a68e6e8a1b144459d850c8fa304f408e47cf8e123c9a2e9c8e311ca0672148c1b50ba5019e033829089f313e419f47cd86321b9430241fb8dee23940fd47cb8a020c1a148c14f033e027c148447788ee2ca423c47c78f7a117c57682290ca21b5a3dfc5910af5040e3de8103193632b40e347b98f721ef663780dd18e11d9e6b88d830ecd1eee1848e64884f25cc21346498b1e19223dccc9b03e91ede301858f02e21dc422e850e883f0bd4120829a880304ec20081d086b30d6420f8b3b0a2102360cf835b0119129630f84a48f6b1bdc2ec47af8dda0ccc3d7819e8dbf0ddc30f86de8f67120c05584ec8f5f05841c747ad81661e7a3d5c2ab1b3236b23d4c40303351e9e048819e8f4b10143ce479f8f3e11ba3d1c1430f391e7e5b78470866b0bd419a46598cb20eb23cec3330d1a11d4055819e8f370134091463f830e0572155c63f05550cfe31f833e857f18fc15f455f8c7e157a116c63f04590b7631f82dc852f18fc14b43038c7e0c0a283c60302e2141c5bc85088f332ad43fd84868f2f02cc150414b8ec2052a3c9c4cd0f23163c2be4535831214d2038c47900e211ba245c6110c42122a3c7c5910b1e05e43c6c68515d91e0601d81cb02d91de65de84a68eef2bac4f3868509951dd657b8aa512ba12323b9c40904ed0cde57b8963066d18de03186368ee305c417a84c101320a223b7c16f0a7a143a326cd9d0872115c326437f80c606fa0c9c2e503260dfa3b6c32b06c61a0c307454f8c060a222a6c54d0a9e067a3b5c597036215e23b4cd3b0fe234f23b3c26d1b31139e7368e6f01d219a224bc4e7171e125a3b2c70505cd1d8e57989d702511d6e00281a68d2b1a542d78087810e14ca3acc1970992037414a82e68e97034406a877b0e961d8431c475583121bfa094caf313e204a214ccaf107c22c6c14c47539cda056c737474d8e9e20fc3ed84aa8e8b2bc42dd806307ad1d0e18c86048e831024243473f95de0c5c0de833a8c7f36ec14a8db8844b18fc112873d1a6108961128d488e7b34ec69e8d291696349a386ce8508123a0a37ac6f50bb118e62da863881e303c40d3452b846e13843674211969a0a1a106c211041a2c02119c2330b760ddc5bc852a8327064c17241df95e6077c386473b85ea1304171473995da1f6c3a884968e33258c57946d5916617b22a9c28f16460a4210fc9630aa5085e10b821f06651b166c782b51b21112e2258b2308991ace1718b3105d1154e54f848489d72bdc2f984ea8a93154c2a48d8f1b22361c5ab8d7a8cfb275c4b189d081ff131c07f84ca890b2bdc2338ba7090916560b484f08b2739b44aa8e6e86170c2c2ca42f38616164a155c2ab05e518fe1128d4a8b2b1b542ca42ff8daa3c6a17ec2fd0c7e0bfc72a45cb85fa3942184c2fd1c9d0c1676b8308852b0c14576888915d5028614a80a082db118c0cd845d0e31057e0af816c8b87170c57645c18d662bca0dcc1b90d8916ae4ba85aa89cb068c2e544d189a20dd42e0434b873a) (q (ReplayFast.packedGroup 6 0x112a232cacb08c9219e25b811c90cb16442bc4807897612ca294cd2715de2bb4688845f100d05f6231817c810f021c2944863933a268458148118882204427c436d86da067a42fc2cd0171216e25d89f108e92166051817a876f27c41db485781fe1992415c93f11fd1c0e57986f913c21b9c13b815710562bc2226c9e306661c04226809f0e05080e57785bd033e05fc101432583120c9414e484989622c02232caf312c611922e1c1a90b8503ee105820f0b7a0dbc07d482b8b6e1d723f5c5910af905de0b8817687b32d9c1ec476d91b61db2111c8571292088a380c701088d19366b78d890c991ec600e801701560ccc23a432995d61b244ed83288b87163c2e147798c661cd222cc0d108b103ee03880fa859b1ee42078d31102635c4166882b03e11d561ba84df0ea91cae1ba84a48deb1a1452887b08d8324f4395465f85f61bd22f7c4cd02c219222a6c5b10681123642483e486a713342d8857e8453390c24641d595e20f645b5835281330fe40ea408f8132023a10ccd3b1a7a08a4576845f15de197c10c44f784fa098c359431595e61de436e411f82c2188c02b83150272047a138caf70c6617ba0f8c7b9081e34c440983db04e21fac6b382fb03e2153427b46838d061b0242bc62d1296088a417c0af08c50db60b0836d0a651dde57589e70d0a1322285c16f0a7a142a126c4b7049919a657b8a9f0cd11afe35f87768cd316d423343fd87fa19a2386c145034d0fce191870c841306a42de820881d3202441783f301d20ad427c40f182f203c22a1c9e70a8521362c8858090872bdc4008acb066d20ce4f3868507191f1657b8a9f10991cc657b880b0e6114c60c48530843308640cf479183521e4a19dc32506751d760d487908cc33c841e786608e8f2bac364817a8e3316442c0470d83161f1410e46fd90662e9441a452d82fe14f4296455d959e2bca2abcd99057d04f66578cad027a19442ab855c8c730c2442144598eba1d1c31c420d8f72116205fc0bf041917ae368832a823716c408d45618d02131a2a2caf715961cca237ce7b0add0cfe27c8457067d110619f844108ae13e21fbcaed0b1e0fda22cc40b10250fde57682f508dd001e22c800707ed13fe319871915ed13f650a88fc89e70364302448d95e2395c21b87ee88df05c40f441dd8c961aec1f3405580aa11ba08dc48d0c662df4246811b15e618444b181dd055d123608d8af712c62bca23ccaf11cb20fb440e411b823617ac57b411b823617ac2d78af315e22bb457588db09e62a7c55a8af313b611e43868545091a1bdc1b544f38b1e141a23ccaf313b60e8c38682b98dee16d208dc11b15e62bac2d78af10c6a276c13b86f70de617ac57685610a0e2bdc2da821e82372bb437e81b102361ac41a8839910a5046e576858f0b5e2bc421b8e570dfa36947218d130db608940058d271a621ee41ed87c71aea15241c3856d1af6361c32680b70612399473d856f1d9a3cfc57681b116fa2bbc2bc8c9b09e611e405c8e4b1cc2045c75585af15e210dc73d88090fce3acc76285730e3a0c2c7218aed0dfa06c46d28e570bd63da417a86b305720eb43f984ff09fa1dc413181e300521304201837516fa2bb4301885102e2046c28a80450666079a429c2f509821aca37ec5eb0b5e2bc44298af715e62b2c10f8a09140e1bf2429caed0b1e141a3b8cc9b0ee121462c781710c06144a426c5b509090bde05784ec85670bdc159484b82ae15e22aec55d195d1bd622b84f68d231a4437a43059d820c12408c65b07411a3e2e58e648c0320443a944c38ebe20fc300431b95e20cac261868f063517ae3198b7d0c2217d420282410bd51dc66bd8d671a4e344c64287b907b62bac3b88aee907732bc0648cac82cb06b40b2477189e610ec3b8482f9cb22bc472687e51cc2390c1f68808860306c420f8b31105d0bb617a82ec858f0b1c18042ed8dca0bb2300c83b172e180205dc0bb01710b165bf82c48ee313e432d86bb0ee232bc65683a1027a001415a484783ea0f6a421ce65107b39ec3ed43a59e2e3c9479c840d05160b1c1d28300885f3c5c7928f39081a0a2c17b82b3074b10bc1d28f33079d205e72187e48fd7359c6b78415102d1fa675a8ec48fcb105c40487eb086e396427e433f9ace0bec27c854d067d1dc66898aed09f20cfc32583e787ce34ea3a5c015001a1dc206ac0cf01a9165606f880d0e95157e269823d0b290bf62af82fc845b08b417e45638abe158a1c3c22d0ac50bde1c382f6858f0e1c163456f8fca15ba3f3c7e51d491f6e3f28ea2844b08943f442bf9b660afa3e3cd470fcd1bc641386f08f6b236c24f478f8fb62bb22a2c95b0a891d9e3e38aea8e831d0457b46d98b1a1e3a10fc21f15ed0f3600f801b07991a4e47087b482bf13840af41b983722bba268c40309a111e63b38478835f06bc349433f8db20cfa2abc5570aaa067a2adc55b1e5d20e644887f510d90aae6cc84f683e307c415548318de61bdc0ce482f85ea0904174482d84e21052113c2270fcd1fae73c87ea9057115c6cc482986de067a0efccaf027a32b206ac0d503bd209e2888b370a151a4e06d869290472bcc4e989ef097d208645c893712051576656813f0ab920460e784e6852f0e8414b42e3825e0b8a2c5c2ff1e4d13ce6428d13102209c400284f284631fac2c58230903b) (ReplayFast.packedGroup 6 0xcfe147839482bb06140ae42fb85f60cfa0adc15b07b51e0e57989e10df20b6a24bc49715d907fe5778323031607fa2c1c58f0522160a1f2c3e515e110f632881df087a0e823b1c5910b1e1e341c6447995e2236c18d40ff95d61a1407f423188f208c440444cf8eaa133a370c0430dc11b0606e86f905c1128e0ce87490945109e577831d084e104224ec9e70d810ec61d8849c8123137431980908407018c1ef401d8352008400e80190b62080a2fbc45d0bed18fe322863f0335024612080908e9b1cbc34b4745956a0dac2434741858e18d4159461b8de60ae2048c4050121147657780630a3912f618c85af097a186c004447f9cb22bc42b2856d0fe20c2223bc1a506990f5e204847f08ed0dc65788371073a0f5a38fcaef1a4e117c369471b8c9a02da2d1c85704f50b8e17a82e2851f168c2d68b0082d727841b2408b95da05ac045828e8a5314a421d46df8f360f8a213caef084e1b92038c0710a6515ae4b784090dbd15962b2856b08723992335c6110f4917762ee84aa8bab278437c8acb004e0d942ea43e580c616dc1eb43db86be23ea1c5c7b907b5066649d893903320e2c1f2465b93c2236c32d4347907e0d1c335465b8cb6192c37a470d8b2e15f2380c6f913e21b7237ac32b0cd71fdc3354445913a1112340c6c1127a1a0444e46e984ba098c0f146d39a62204a34dc0b50da612dc3cf45df9122177a2ebc6210812175c3a0460b8efa1e2c3c98aec899f05940cd435986b2053a07bcaf70c22133c07b44f182ea13c2149c393052517c66c38d9c8bbb28f45208b028a43077c3fc451f8ebe1d32287caf11cae10dc40e415995ee10140ac43bd877a390a275caf301ba25643b1447595e62b2c387407b80de01ec23a421d8a3e148410e449190fa2b0c2484401896210020a9caf312c6054a048c6110e35022e045809103d1126675d8ebd09321f8c431437395e20dcc3a2412995e62784094449b95de109e0318aef030a16ec10e43b395da1a1424d438395e627c41e943458ea21bd216fc4df0dc90b6e2598bb909690b060b8804485130ccc38040ef899a03ba12dc9e70689059e57685d114a21d5c03c40f380ae1f42077c28902ae0b7c16d82d701ba03645758af313c203cc2138af104b604442fc87d90b221b6457688790d0a03fc47f855f01de177457740f395d62bcc4f080d90512055c16f82db05ae037416080f315e20ecc2c7857f06a62bbc28784eb02e22b2c02286e7004e0d94403840902ce180c40a8382884f2bcc4f089f102520f4c213450f8a1e2baa1d9caeb15da0ecc1a98aef0a1f13ac5798acb0bc50ece5758af313c22bb443c868501fe055c1d9859111fe0cac275814515961e0c3c2803b0dcd03ce57589e104b604442fc87d90b221b64576850f10f21a143888aef01fe23fc07985dd8efa1c32287c4f106a616c40c2850e86072bbc10785dd0062063a149c58d0d35058e0b185f083e7194432a87e10431059e576858f15d6036406d82db05ae0b0437283030396059c14981e903e62bba249c54f0c0605c404f804511150a26575828905b60b7c38f866d10ca0374078caf313c22bb434288730e2205ec07f86bd01e2237c01b81790c1621a438640f193c22bb434288730f1217443a7874904f600e4078428995e60b6c16f866d15da219416b80dd0582180c42c828915d605d4579866d15da21e434289e10dd2124c3c18785007613aa374c66d02ea22642498aef10d2179437448a580ea024a451c1690d9d0a4e0ce829309d122860878576913f122c3ce489d975a23fa251c61509450ec65d1849a8677138c1d841c195de070402e833a9137168c29b852e860318cc1804671836a0e6433844558362115244cc17502e20f1a20ec1570afa16bc20e8af28ceb2bb43428674858b033c01c82c4912f118c2f248958da226644ca488f88c615da1dbc3b715e10b96191889105c916ce2c885b30afd10a63108ab5085122362ca819c88cf1014233466995ee25a4334488b82861ec2444c4b9001122162c7835290ff2bcc37c8aea87bb118c1ee430383361174181487195ee258c334485f829e0c92337caf1096e0ddc3a245cf899a19ba187c30f033d0b163c285ce854b2bdc16282a48f63067c0b0887e8f232bdc26a86330fad1e2657685d109251b5e2708576895b173425646b58b1e050a354caef0b621aa2343c8711209197e1bb85a48a531ee429445f38d6a1b5c57645d991ba1762044caed008202221b4c5f304820da231dc65f03e10bb611a82ec859b18ec34342bb85760b32348c2bb10bd03a60748af0891b25bc20487b083330664246433b86762bba126c24d15e1170e2d8879089d31e24348442995ee10a4274444b8b862bb21abc35708fe112a304c97b0c11040630f81008a1f13d41ca40938a1e024c0f4403f87c200fc1eb459d82e2167421045818aee2d142c045a98b1a1b1a0b9c46709c605ca294c5a90a511e9e02c81d48e632efc2434355840a1cc43d341778c060d540bb44959e663da424a452f8a662cfc297487f86b6209a108c1710c0608442a7487b899a067c0b0835b10a1024e022809280b7016c198487795da1d2403c4871971a2402437c3190c8a0b82398c205007a08720ffc3f3168207fa1eccaf10b76018c1ec87448d732bdc565896f0e622efc35c446588ca2bca435c40912c6))))) (q (q (q (ReplayFast.packedGroup 6 0x63e02b818e8873395c578868f0871119e2048466897b015c01a81be84633934730823088a310dc3ea40219b22213c6c7401f8042007c21040e781ca039c3a94019802e00642104439886e20f210cc75b0431105e7218817082e1bea1d6c4390759112674c81170f950db6328860085432bb4688865505410d0e5798acb007612d2194caf313c22b2c0b580270bc109ee525827a84b71c04579421d84523a82105c35f06ba1a1a0f9c6f9159607aa0a2c8090d3a1f4c05e41358a5a0db2091c68f0cbd047e32a83a0812f392c04b40ed900607cc31f40c3839e1082060c1610276047a05ec3a1088100f601e8af2812f19a412d403d807a055c46d866e80d7180c0d6403d81da2bdc03580c3037a019443a83230df22bb434289e11596201c063803d0f9213342d8818f0cba1b9c204897912de217407781670f6606fc01a80970666067c3ce816107d60dbc1ad838f0c1a186437880bd018217fc580411d89760962076c86101d903ee0a282a681db18cc0ac8065064603bc0df86f913c2201c26a81bd080a1f2419187830dce29fc53785b1006a197444f40c78d7a132a061c6c900d62bb443a8685068501ae032806b02ae236c126406b90c201ac4ed86f90186102425a40c3834a01ac4ed86f90f920c8c43a8065100e031c57b8545108619f4310898f09c6030c07d818e818f135406386f900d6276c27f84b4818f01ac37c84750fad030e0558451026e0ca2035c06b080a2bdc56584090df22784373877302ae19ba035c06500d6055c46d824c80d7218409a820f0df201ac4f584b30976030c57b82db041619aa061c06b13d604d42df86f9159621d40328323096603b422484bb05b6082c10780c3017a048c08e85bd016a001430b85b10f3a18840ff40c380d627ac37c8acb09660b6c063806b097604d406184bc818f1f2403589eb026a1be45658065064612cc25d82db1682082c1078561018e16c43ce821d0afd158625d84bd0269112637c8acb0c3e112225ec20b041e1f743ce444985b612cc25d86ea81db03b42b043d994a21d1209ac06506461f240d2818e80d7218430189e10df201ac09a85bd0bb504d63e4832300ca06940c7406b890601ac224407390b61b72035c32300ca01ac0398867023a2bc446d8806824702ac09a84b10239010e5788377096e0f6201ec0a3068500c601e8043006202cc09141e191b212f201ec1e1009600f4059812283d725bc2d441e195da07ac5a281e084cb349c577826507e2169232fc83d0d4e1c6a322cd670ec517de5768a510e72199434181a6835b1dbc04640138026003c0d685f6814b12ec4f880b30149187657885af0ce9173632882188a370ec46b3864c86ff0c741bf44c995d6146c36184c8836b163c0da4185830a1bfa0dac1b50d5d171e2c883528b571b441a742a781fe0a9a2d4c9e10d59168620387a88adf10ec2c9865107cd14d62e38af68a5f0bac5a382e6858b187416244e78b6214d225ec8b30b5511ee576858f008907fe41b834f03fe20d221cceab0fe5108627385a087b711bc119856e863f102c38f8d1286270ddc30f84b70f590b060cd85cd02d21082150c8470b25099669383da84b720f438d8233887239820fbcaed05ea0b02058c0b303ed02b602f8264811f02c4203808e815300e412d819c80570ddc2d784cd0a5e00ac0b080a9096e016405986de815313341bb802b0b5e14bc0b0865f073a118c05884b706321b940fb4053899a16bc1c985a880572bcc056861f04662bbc2d78377099a0cbc32f889b096e00ac1ce839f06320b14372864515d602a4150831f026a2c0431785f915da13643b2402b897a16bc26686c7015a12dc1bb802b0b5e1334197865f0b0a04d415084d10dc900ae25b80ad0c3e0ddc26685af0cbe02a409982a906260474015848308f6032c029816c8b4b200c34c863e863f2bdc26e86330b4a0c7a1f9caef037a1aac01e873e86b320dc1f986fc82971e1c0a542a3854605841ac473d899a14320f2c5bd033e010c0f2440b8816204c3e3873d07151d8e41687ab017209b43b147898b261a9421d452f8b5e14ba3c2caf108c619ba28ecaef063a147233ac377096e094e578846304a6066a198c8830ce909861c58592840b018c130417f95de0814198817f00ae0cca23ccaf113e211e23b1cd7b0b251d1634289e111fd08262d882088a8f360c2ab438d944628ac1c641f583ea204c3e3873d108d0f6e1ed8d310f8e1c7c6898846841b2bb4688845f041908b62a3822c8927124c57645d58baa2bca1a3c841068d06ce1ed81b28e3739f43ed46fb9cfa1f9a2b7ce7d0add172e73d87e68acb172c2b246698b96399a184c3090ac90afe6cd82be8173366c05c4225844a35ca2f9c2251ae9002e112800a882b17cc20a443b8be610ea31fc5f31ae1102e3dc840a881f1ee420741f583ea102a078c0f115d50c3e1878af08c771d1457b412f825e18fa251c7df09450c0e1818aec895b004c25642bb857618ea22cc80d08b1136656586fa87af16343b1420384062bba190c96f07ad058e26c81c302c505ae0b58af2846f08dc45142c58642222206bc0d70cd1068e06882c482bb068c0ae401181b60e640e28010803b007457742db85b62bca274c8dd09d11ab646d86ac845b152438d822c87b707d42074233831208ca1d8cd7b08ae17c21cac3b115d9) (ReplayFast.packedGroup 6 0xce45758da5016e169c1c78635059a06d47558117065218ac12a42cd95de2bc41c78e99086e395c721840f1ace0894190831f0c9a158c2b683391b4a02dc2d38d271a220e2c576845f1ade1d8c0b38e9f1e7e18d476684d284ab107c78883cf1e7e3b347908460836b2ad40d8863502ee1cec57782f505ca05c42c78af1099a141c0da884b06be00a457981e313c22b045628389059a1e540cc82550bd60d3a182c6351e7e0c12269cf21079e3c4408b80910a090e3e74c8c85081e359c112831f0c9a369405b85a715e210dc72b8e430642158c2b683390c062bac79f838f0b9a18cc317863115e63b3464d88db04ae3aac08b813c871f3cfc7218e57081e359c112831f0c9a369405b87bb1d322bc421b83210ac615b419c8f111ade349c5778aeb15da344422f838b0ec6059c7258e9f071e18cc5798ecd11b6095c75585450ac2134a1c7caf1071e236c579438f9d32359c18f8d6f1b4a2bbc576845f1a4e34441c587631c86395c20782250c9a02dc57884370642158c2b683391d32059c74f8aeb1e7e390c72b87bb15e2095c182413d881e359c112831f0c9a02dc2d3862b0e3a3c4457884371cae390c19085630ada0ce419483fb1ade349c57784cd079e19241dc8537027a0c5c1f8874103ba0b3c0b3838e8b9b107c2e6858f0362133442582568b9b3cfc78883cf1e423b3425642fb9ace13e429082fa860b392c7888eab0a8a158408b80911d5e0bcc1828458892b392c75585450ac2045c0488eaf07f61c7424a45cb822e1412269c1171d5e0fec38e84d283bb35ec6c187ab03ba1d8a18fc40f063d170e57b87fb0aa916ee38e830b05fe162c18b85ad9e6e105620a8740894707ec251459b91b605ac0fd85b486df0dbc0cf44ef95ee25e4277458795ee25bc3cc455595ee25bc55a87348a972bdc55a854a8aa32bdc55a8774892b1f3c35b8f371e2a3c9424a447383361684239454b92ba11aa24ac3b909290ace107818f863a063a113caf1086e395c72184571af6344c36d800b070e15b419c85731d9a34a411385f3076202dc2d3862b0e3a0c2c2cc831705660b3c2068f370b161adc7578e9f02ce02ec1c58802895b3aac08b84ac88b33c8478883cf08b1106672b8e430f76059c25743039e2a3cdc330830308320b3c3a0436f86de1eba269c6b71e2a0fac331840d059e134a25ac31d093512be72585450ac21182256c57309690fd67218eab15e2059c725854707b6158419484ac874b167c1d2405b842a016c19941d18a6e188c07584af07ea074225ec4bd081515262c985cd0f11151e21b85ca8a8310dc23744b587f612d2291c1170a1f15d43f484ad85e612b223ac31708e914162ba87e908c10e3e74f838e89a70a2c15944bd8d4a1b4a0c4c1f50d4a0622163c59f058d12d631584ac85170a2c1e783b8871f3abc20686b71e6e3c541c744b39cae2bc421b856c895b166438e83170f9e11d61598f37082911a6315846187f61c7422cc5990f9e0b1e18b8f37058e105620682ce85ff0bfc2cd43eb85fe3ca21dcc7090b350e3e3848f2886ab3ad476343299d66161a005c00b0a950c860058548862f3da428243039ed21502167cf690a450ab605182ac83cb079457640098b5a0022154c1a9110903b60fa80ec85271bcc3044239899a0a4a11bc00f0959037e06f8458811f08e404742098366105206bc4d3046d034e06980d68247048c21c41b3881618fa09ac5bb026906260d9881282cf390c287410188c6170a078c9e10de9031e6bd84570a8d00f601e84cc80e7236c4f084b300e61c5419940b188760aaa03bc5910afd00f6579803d15d61be407881bd06a500f601e86330c6a16c432e8af715420b3c3fa8aeb15e61be4078887501de06f44f0841d004e0d9425984b50b4a059c25d8409018e2bcc4f08365097a227c3d983c50f3a16d450a8a19033e05845b2867b120e0d6c49f838e807b2bcc01e86f915d500f6575803d0f222b2c0de87550202187c29880f101620d4c2d882c50312187c059831701de06f416c862f064a178c03b8354816303bc0158af115da02c425d83d28163187c18b846101621e8c203812e80ef01dc15487970962188a0d1c057041101e62c8858f00f1029e2aa80a70aa22124190403d95e600f437c8aea82872bc42d48784818f2bc4337849b105e081201ec1bd018e03c416c8aeb0b62197423a81bd01de050c4398791159620042ef831d097a0ccc0ed817b007a107434289e10dce028c0e583290966201c204870b07d61e1444989ef0f6613b43ce85cf011a067c0b080b508d218840c58b5f071e20d41dc83850c59031e078835280131864004403d95e621cc01e8039018d00f6439880113c20ca41a1803d0345050e57681bd110a2bb43c8880115d621d457981bd0b1e10742d28acb10fe278425984bb0e0610240a182cf05860c0c3d9887a8b5302bc10245a59122175223acaf30f2216c457586f901e211d40ab86c68a7716342c885a481e316342c8858f01e1048605581370241139e266861f06de14ec27345a79c862bc472b84370c71135e48584d680e3067c1b78070818f278434280c68b4b275c3b6450f9c96143a10cc6550ed208622b0ceab0b4e08cc75945459d56045c2b942338b9608cc37d436d995e1cb465641459af61a7440481450882038c1b6452d9166241a26ac0c1037d)) (q (ReplayFast.packedGroup 6 0xc640b286e50a5d0bfe0d882f502e207dc03a887a853b0a7457842ed846e09ac04a429d84d62b34180825711ca238c167426b8d6206c41cc839710a508de74c840f1ace089418f864d1b4a02dc6b78d271a220e2c5778aed08be1d8c21c8117046e3aac315822d09660ce42ba8ecd00462bcc79f8aeb012a02441768acd053a1adc7578e9f04d635ec18c8af115da08041a886cb012207ec2ca803b01ae1b941e58a510d0a166c1e38a2909090bb610083510d9605a214ec3cf1e4216ea135ce57046232141c58af115d6164c27c80210c96278446d8a510d0a0cac64d89071176204211bcaef15e2008c5798aed055a2baa0c3c6b308221b94295818704d60a720b4c60306ba163426687210afe08f40b48519046d0b3e566896f0c760dac5df8554855b27c40f089e111b60524108429f87d60a6e17f84748523395c2288af085033c842cf421183f622320f5caeb15da07ec3428a5111b627841e3875105021bcc153413d9ace0c7c6b78d7b1b06349c5778aeb03ba1eac1c580ef8cb6294468940a79e420e9204ac60315e22bac0f5817105ea1d2c2c781b115e6084423d8095046a1ffc14f806706b60c64359852f0c6a18bc31880db0f6a11740538512812b07ac5788aef1d32359c18f8d6f1b4a349c1088d13071607740b38e9f15e6236c0118aeb13c21a0417a858f02e206c40f18689088a24dc3898d7b079e103c112864d016e169c11684b306720c047668f3f19363c846428aeb027a03bc04a428b874210ea117ca1909f908465788af315d607ac301802315de278446d85ed144e286450f8685071a29440bc86d503f60bd40b8836b0b2a023c01d819d01e21994379875f0956213c1b48287065a209415641eb80462bc45778aeb15da29443428af303f6278446d83890e8a1b541c68a19144e0f1c14a8881110e08443c7810f03d6090431986b283d707ac578421195d62bb40118a5115de2bc457989e111b61b540fd808f01e107ae1b583a70659023e2ca808e827b164c04ace9909f208a42818355022e15d435b85ba80471e44011880b012903be320843a812b025430185c51d32103c6b38225063e19346d280b71ade2bbc576845f1a4e34441c5876308722bc457580ef15e63b3431a8633045a12cc19c8023101e20342e9825705d903be10880958c063a645788aeb01de18cc04a86350c5e18c464d8af311b6095c755811703d60e3c7668da5190a3cfc09e41eb81de18d45788aeb15e6236c12b8ecd0c66103c6b38225063e19346d280b71cae390c3dd8e99045a12cc19c8d6f1a4e2bbc5768d1108be0e2c79f876302ce3a7c02240ef80462bc457580ef03d629ec54087b515e507ae077802505162bca077c023048603bc17a829a81df3b3479f8d271a220e2c5778aed08be359c74c831f1ade36943b181671d3e103c112864d016e169c11684b30672134a022ce4b1e223aac2a28561022e3abc1fd871d0d6e09b2011c791004603bc01181eb0c060114688874b0b3a036c22e404580460114148802483d7008c02280959d32103c6b38225063e193411780b70b4e08b4259833915d603747888af11ade349c5778af31d9a2b343da81eb1d56045c1948633004a18ac1fd845f08b61c7401d8f3f04da072c35b86e51d5e05dc74f8d1102ce0e2c3b14045808a03bc01140458046025406c8044812b008c0128af301220a2a012c60315da163c0b8817703620bd43a581f703c6009422e87b70982142404a80750dd90a2e57589e115e2236c74c840f1ace089418f864d1b4a02dc2d3822d09660ce406e8f111ade349c577845f1e7e3b3418a89f101b63aac08b83290c560bcc38e826d0d6e3abc74f81670ec60e2c68881770362214a136cf111e2a0fac331840d059e0a2c3a040238f22008c20a8aef15d60c9c136441595da1674576858d0c0616243a5845c864f1364579426d8046180c13685c51a2109b613682919d9a3a642078d67044a0c7c3268da5016e35bc577845f1a4e0e2c3b1843915d608b42598339052218d431982ed9e7e3c441e78f2109590b8e100832685232bcc31a8af111b6095a136c02304230804022408f83920672022c58d099a0d4416086cb073215e2011c79115e22bbc575804504da163c0b8817705c60e3c2748af307a6236c4f086f909760d0c04782f503960a44108819b10b2078c01183190c9d0b8e1368177008a2bc45778aeb05c613a457988db13c21be41a1808f03960a44176438f968e2062171c603046a1d2c171426d95d609b45768af115de224443c8af311b61752136c3cf1c86395c022826d081e359c112831f0c9a349c688838b1ade2bbc576845f105a155c3dd8e9915e210dc19085630ada0ce47888aeb1b4a1eac0b38e4b1d3e0e3c319863515e63b3446d82571d5615142b081171d5e0bcc38e8f3f0d6e0ee478a831707d6198c20a438f9d32349c688838b1ace0c7c6b78aef15da117c416804504da36943d5840f044a19342ab8af1086e395c72183210ac615b419c8e9902ce3a7c2d38f3f1d9a134a166c1df0569011657582cd071e01145658af2871f2bbc1668aeb15da1364579404585ea05c42c7887f03622bbc30185e3008a0e3c16c80750bdd0e3e43f8aef0bc605c40d882f50b1e078c0bb84cd092617ec33642cd9d322bc421b8e571c86103c6b3822506420c7c32685630ada) (q (ReplayFast.packedGroup 6 0x130440b8417095e172c214896f1d3e3a8474c8019074603f472c42b188c60df2051c35f0146261c22341879ace0c7c6b78d7b1b06061a152c20102d90a7e57681711149054e7258e591cc232145758d7b028a038400c8e9f0a06054a14bc0e1003103f634289e711b627c40fd88ff0152243c07e88950a75054e3f481528033359c6428aeb0fde006407381cf0d8a0a5a0c3c0b9030e0872061ce4b018502c6342877f016109ee57586f30d7d030e72c8e610185038e071860084770f5413d8b0281c7038c1d0401f84762bda00ccd670fde007c00c8421056a0a7a151c13b16010876693821d15dd06d62ba86b707f606d2061cd67190a2bac40480e901ce14a41d0865101850a7e32882dc8523326c1898d7b01c10a0630185c484db11bc1ed83ed0d3d03866b38c850716164c0708aea8047008c0488af6830f359c642831f1ade35ec6c18d2715de061c57542619ace321418f8d6f1b06103c112864d15d6155c15f81690a51012e3a885dc8047008c5788aeb08ca012a12ac4350a0d08c632881df00d508765768d1108be09820f9c507087e153a0eec1c30dad035e0e180d6836b3c5414f418783ba0fc43d5816986da14820a9c71d1e2215d435b82f304d9014606e815315e62ed4387404b80960d44048802315e22bbc575820115e61b2c4b189db00a2187c059816515da07ec0b481870c6a09dc37987c482d30c6411a835104021b2c301858d099a0d7406b82c10a221b9400885390a6e0584208852f0546027c31884890e0901460118aeb15e6276c4b1809115e201440b48635027905a6025835104021b2c0b44187863208d40c3413d84ee186c10f40e19022038417d40519af6012c1a882011d9a024408b8c85081e359c112831f1b4a08b432680b70966395c5788d6f1a4e2bbc78886030b1a0f3c266835d0b8a0f34160851115da3444008816108be0e2c15a86510ec6164c347854109f208c42a38c9b0aea0a441fd8ea10fd21c741dc8f3f1e420c5c3e785ac80972bac5788023009600c457682f503622bcc4b18051046a0c6435983350c6a1ed2028caeb15e2008c025803115da0bd40d88af311b6258c2078d67044a0c7c3268da5016e395c72187bb045a12cc21b846f0122045c09e81670a8e15d43b882291d421fa40288243101e1acc31a85c10f89014676680911e7e2a7c4b181171e420da435b8eaf1d562ad41d1812905720cb2025caf115e6008c4b18c85081e359c112831f0c9a369405b8e571c861eec11684b3086e11bc57589e7012235bc6938aef1e220f3c7668c9b012a012c0288635040e1ed41c78aed08be1d8c79f8f2107e901465788319046a3b341e78f111cae390c3dd80911b4a104c576845f0ec63cfc0b3805109d63c842574051863208d4059861f04021334208852f0d960bbc17c84d106ea026c2b485710a1a0b1429b862301d612c439b404b990a349c5788aeb19360254266860315e6236c011896313ce02446bd81b50c6a2d1c10387b5023a07cc0bb82f50d6a05c42c78507083610fc3d9854f0f620b2426086e100a207b402581be836b32146938af115d6326c04a840f1ace089418f864d1b4a02dc72b8e430f7608b4259843708de045c6b78aef043a05dc0d882f510a6077435980db02ce392c12185470b9a15d40da856104a908766bd8c851a4e2bc45758c9b012a3b341e78f1115e6236c011840f1ace089418f864d1b4a02dc72b8e430f7608b4259843708de279c0488d6f15de2bb4688845f0d0a1d8c2c988211e7e059c408854704523a8479085ca83e72bc45758c9b1d9a236c642840f1ace089418f864d1b4a02dc72b8e430f7608b4259843708de008c4f38d6f1a4e2bbc5768d1108be1a143b1859310423cfc0b38811043a0112058c77b0151029678883cf06050256266860307160fc4688865103be163c0d64031917e2944419402380462bdc31982410bea1014152402395e60254575802306a22bbc26c8aed0b2e2bc4100803080cf1dcc40384ec80631be426c8aed05ea13a44f088db0686072c0b8830d0335008e5758af315e202540f98acb13c21be43b983d309761ecc64d802315de236c766829d15da0bd47558f3f02e202c46bd861f046a02940188066816302446938aef15e2008c04a8aeb0df2278446d829d1a260e2c57681171d32103c6b38225063e19341908e430ac6395c21b856d067215cc3408d6f1b060a0405885a702ce18ac74f8eaf0d6e3c841b4429d95d621e43be868514a203fc15381790cca0d12058cd67190a0c7c6b78d8315d60a7407180e50c9602c214ecd67063e35bc6c18d2707162bbc1f3856f053902c61d080b0853b0aec29082aa8503155c15f864b07ce164a11bc62b0e3a0c2c28083071d5e1adc78b83eb1e420a0421740a79e2e0fac053408b83620bd4301858f01160bfa04ac09501222bda04ac095046e0d440b28f210539059617a8164853b3cfc176802315de2bcc5788aeb1ace0c7c6b7840f044a19346d280b71d3208b42598339012a08dc14e8ecd0c6218bc18081171d5615cc5668e571af6360c15887ab087218ac1b486b71d5e3a7c118877103f6165401d8af113c2236c0b584bf0422135c1aa43698b760f3a1aac8db13c22944342852d04210ac66c78d9105621b1435d835d099a21ec42885370c4603ac2508400865316e40cd4165846a) (ReplayFast.packedGroup 6 0x39e57781b7084d00de5758aed0d0a2bcc37c89e1159600dc43c88db01f605ac2e840e5852a21e435940d195d627845768a510d0a17dc2d186f7011d03363728676802f005c0d1406f899a1a8202ec63504d500966428024801b003400a855f099a16342d881bd05c615f2028caf313c2236c10389f10c6a0c5406e8676802b1e44028801501ce1194575402582a619440124051899a014457b840504e10146006801501ce2bac028858f079a06a40b8860315e60e0c1e988db13c21be456584bb0ee61ecc40585ef0b7a01bc2d2818e804b359c688840b1ade2bb43b1802501ca0862028caeb002a2bb443c86850c0600342d884cd01ce2bcc1c183d311b6278437c8acb02f6216425d89ef070a009c26380ff02d609fc3b987b30ba21b3440584d9037a03ec122886d0b22295c2e384c502a206b416182d906f603341f98057051a21541ac4015802a1e42022cd11190a2bac150828a804b359c6428d11081635bc5768aeb02a6047c3b1401581ce003457988db15d600544f3802512c6011431a811d00a218bc31884cd063a157c301820101a205c42c7864902ee14240cd841b00ba1ecc26a40d1801a039c00a8aeb13ce00941008af311b6258c022863504b23c843198ecd037a16c42078d67013e390c6d283870abe0f3c788822515da3444342840b0c9a02dc18480d11cae1eec07b8f3f07e903de6888da519360034642800502a635ec0ef861f016608d4273885e81a3118c48a83410c1d011600680e7002a2bac4f3802515e6236c0de84cd1b4a157c33b80dd01b21b9418a8f3f0552179c1a987d906ea12ec5768d11013602742c886430db20f5c72b84a50e8a1c4c6bd893f000a059c6d2800d0abe1b941ba84a51af600140738437190a103c6b3809f1c860e1c2b680fd0f7611bc57580dd1d9a133400a89e7063a326c30180910f66261c022850b032e3a841b780f30fde006c081854909f1009657988db072213ac31a8676802b03dc012863501ce2bac3198af311b6095c100800d1d9a06f42d884cd1e42180c74c840f1ace027c7218da5070e0c742af80e7086e3cfc00a81710eba05dc17a84630dca066c0b28e5700ba35ec2b681bf00420ce431280d0804b3c8474c840f1ace027c7218da5070e00342af83cf01ce10dc7888aeb037a19dc5798ecd01ba009437288db13c20c5434285c702ee27c447f8d11122a1d5472b8d7b01fa15b43dd80050672059c74f83050929005608b82011d5600347668e99190a103c6b3809f1c8636941c38c9b079e039c21b8f11044a3444091840b1af61934189861f016608d427380b71cae0c94184814f0672077c0a980148247103c6b3809f1c8636941c3800d004202dc184833915d62bcc4f080e711b63b340de85b10abe0f3c21b8f1115da34443428005002a395c0318463096e0d04415818281870e2c6b3840b1ade360c06140fb95d62bb434280fa81d3069417a831d01ae0ba431a87b481a33c446d28411016e18c431785a701a212b2010cc9b190a103c6b3822515d619342f88125031200843f040138c6a004c09c40e39cb2390c0028e4b1cc2326c6b38c8501d2038c328843a81cf0034578855f019e1e12071cd67190a102c6b78d831c862bc457580b9101210ec07380e2802b048c00a415995e20364372846306e5054e6b38d11081635bc5768209038e1eac35d8d670ec61eac32582188173396405c865701d104e62db81bd056104962078d67044a19342f882cd0311030e2c980c281fb359c64d81f51ade35ec6c18c85081e08943268aeb0aae0afc0b4843a81a33cbc79882b70ab6156409c82a2800b359c64d81f51ade360c64280d10f5602e400282b503be10ea06bc2f508ed03460fa8d6f190a2bac6c187ab0172008414540cf863a03642d440c39936321457582ab02d207c204fc225064101be14a887903d10056725862b1cc21c7440488050369003600684cd004601bc576858f168e009400a406f80de008c015406f9e42326c6bd8261081e359c112831f0c9a0c8417e8aeb001a2bcc3198af715de13646d281870aca117c01185af168e18d41e78f111a4e3cfc0298e431c9619a41ed806f013e34442c782f50f260e7c1ce84c103e501be64d8d7b04c2103c6b38225063e193419082fd15d60034579863315ee2bbc26c8da5030e159401180531c86392c33483db1e7e3c84342845f13c23b34266862f168e18d431883cf1e22349c74c806f0c06025c68884ad02e2163c324850712de081c20e81ef0a6e0d7c061825911fa3a7c4f98a4b14ae1264287409f9c86326c76680e10fca105c2568aeb15e6278457b8ecd040e114c72c850f1d42024e64d829680df3a6404b8e4b0cd235ec64d8aeb15e6278457b8ecd01c21f9474f8045040e045c0a9401f95e6034406786f7089d005657682f502e2180c284835b01260a7c04f862505920a1c0378124801b008c57980fd01ae2bac4f0801f046a00340e282a4801b15ac18c84cd0b5e223c3608361001a005406c8443159621ba07ec0230472056401180fd038607141524239899a16bc3018aed01161d2c0bb8583047a118a07ec0911e42326c6bd8261190a103c6b38225063e193419082fd1ade2bbc22f8d27012a2bac26c8da50ec6159401182391c86392c33483db099a0f3c7888f3f0bf20d840888d111d9a0e7c1ce859101c2)))) (q (q (ReplayFast.packedGroup 6 0xfd40d48691015219440ef859100d501ce007861f01660c64579805b15e2236c57589e103561334039800f03620c6406e833480e7201c3b980670e56120423e87cd0dca18bc297807305e2060429e833e80af003c30f80b315de0c9439f84e700ae053a02dc00f0055004e31a84f30025003e0488af715e6016c00781171d5602bc57884371b4a390c6bd8c85081e115c0058387041a17cc1d880b70612395c3dd846f0ae62bac576868511b627841c28083158a18d479f81231e22076c22f8d110ff63c841e78ecd0832118464d80bb0c5606cc40185a710760e2c74c8aaf036e349a057c09115e6016c0078aed06ce045c04186351e7e36947218d7b081e115c0058387041a17cc1d880b706122bac0918f1108be34447558f21079e133476680af096e2bb42d78aeb13c2220c342811f0d921d9c05481530b220e7c08881c30d9616840c784310e1502be74c83390ae6118431580970176200c1c582011a4e157c09c408381062bc421b8da51c8635ec642840f08ae002c1c3805b001e08342f983b1016e0c2472b87bb08de2bac576868515e6236c4f0838501222bdc79f81231e22076c68887fb1d9a03ac0d48c9b01761ccc0d98aaf156620ea041c09115e6016c00780599e7e36947218d7b190a103c22b800b070e08342f983b1016e0c2457581231e222bb46888377099a16bc1978ecd1936020c25b8af70ff62bb42d784cd06ee2bac4f088830d0a047c0ed86c912c61ccc2f487770ece18845578ab301ba02a434b879f0a661644525818b016a02ac0b086c7019201640ab83ef04b20ffc0c6862c81073a6419c80a5012e02ec07681b3071632bc656865103be180c6938141027e04d40d686190b09003e0d8800f0c6a0bd4359400f9e7e2bac0488af715e6016c0078c9b079e3c846d28e431af6103c22b800b070e2bc421b8e570ada236c3fd8eab022e020c74c83390ae63b340b580af15e6003c57888db01222bdc575816b1d9a36947218d7b190a103c22b800b070e10dc72b856d01063a6419c8f3f193613342c789e1018a02c478881a90f7602dc1d885f304620622062caf3001e2bc446d809115ee2bac02d816b1d9a020c79f8c9b0b1e06c404380e8815f349c18f85f3076202dc3dd85a7035218ac78885bb09de084432c8d13030d021e2d884cd0cba045c7558da51c8635ec642840f08ae002c1c38af1086e395c2b68e99067215cc1e78f2115ee1fec575840912f2128c689840b0be60ec405b87bb0b4e06a43158f110b762a8432c848b02ce1a3405d81b3195a19440f240839e7e2bac0488af715e6016c0078c9b1b4a390c6bd8c85081e115c005838715e210dc72b856d11b61fec4b18ecd02d617044388f110106258c07440839a4e0c7c2f983b1016e1eec06280ea801f3cfc0d8805b1b4a390c6bd8c85081e115c005838715e6024457584cd0b5e1e4c2fc8ecd073e18d464d80831a4e0c7c2f983b1016e0c2400785af036212dc579858f099a044c0488af715d617e431a816b0c6218bc1bb87fb12c61ccc2e087c5093e1884299808702e20bd429783110f3e180c12a80ab020e07440dd400f9d320ce408081b10b5e163c266811315ee18d40b589e101622bdc55084b70c6218bc31a8377099a16bc197858f03621fec29a848b032e119c2468533010e1e7c23e833309f602bc311822b0f02003c17881fb03d1040678880a5012e031605d8095812a0542058c22f0cf616d2041c0cf02ba118a02dcaef012236945798c85081e34a425e85f3076202dc02d80831a220e2c0de8aed15e210dc7218d7b08ae002c1c383091cae1eec2378eab15d63c841e78c9b01da3b3405d8e4b02ce15142b08f3f0b7619642f4803103463c4431a80ea81072bbc10981a500b62bc421b8da51c8635ec642840f08ae002c1c38d29097a17cc1d880b70612395c3dd846f15e6236c0488af70ff63aac57589e11e420f3c26685b10cba0c740588ecd091e326c2b980831d320f142d3862b0e3a0c2c03e8aa11e7e0aa431a822711061a143ab8a510bda08bc1a38467103e180c051407d9e423aac6d28f110f9e01f432c816701760254401408395de236c57b87fb12c62a9415486350d4605ac2e0802c80b704045768aef063a06f4101851d010616dc03184b715e62bac0dc800906ce1b941a682e1018a016c0c784630f0a15340da8182836f06f45758963154a17a43bc81a2836b236c49f874482032bbc0ae80cf020106a674c883d0149061e1c5818702cd03ae79083cf07e9029679083cf095901f679083cf0b32029201ccaf70ff6238401c803b052611ac310869a8093278447f86870d1219ec1af803b0696072c0cd84630f79003e38384b70b5e0ddc318862f036206a400784e102be1d34038807d00b200fc37181d50ace0fe402480eb05e207b20d4c4b70b5e0ddc30e846309be00fc34a8070834f03743a141a3863a1b020cbcaf7065a119c345418f880e0bda0c3c151017505de0de85c682d31b44420834e8163069415940a995da1a1405480b110ed0596730814482a72bb434288a10e3221dc0544151990a0c7c5758265100632bc65686510e4e0f9a0a3caa115e625bc0d086ef003e16d2092caed0d0a220c0d088a10e32091c43b867f007205e430b85ab034d048e1988aec823f2bac35e81468207045c3f440fd822e15d207bc5431d31) (q (ReplayFast.packedGroup 6 0xe1c72b84370ada2bcc07489631d320ce408b857301ae036c06c897b12f23b340068f21099e35ec01080b70b4e18ac79f83690cb2059c0028d1314a2084432d8d290f5612f4309401381222bdc00182f503621acc31a84b700262bbc5758af313c200342d7837702e2163c266841d02d6180c045855300ea29443a286d5010a0ff410887a710f5012657b8963003e1f1200dc4cd0bf1004e2db81b115e60bd40488af715d612dc35980d700c618d406c80db0e5e139400d846311b61ed43f58012803703643c2401388120124126893f0305003e38e830b0b160b1c31a829a80072bac579801315e2024457b800f12de04a45758af313c2006c57688830d0a047c0098af111b60e140488af703b6003c4f8800312de037437b831900ae18d456286c105ce043c26681bd15de013436184c90eb21c94391810d01f20efc11d899503ae1e5c1bc84b90962226c382405795d62bcc4f0801315e2236c0488af70722003a026caed1106199c57889f111b60cac23c83a91722231419e819d0e92065200dc00f15e6004c578800301222bdc4b78aeb02522bc446d89e1034e18d41c840138056000e0488af715e6003c4b78aeb00062bc4094809115ee2bac57989e100062bc4007801315de006c10386351d9a390c72b8da5190a103c18f85f3076202dc3dd8c9b15da3444693838b01da02ec0b3854702463c4422f868511063cfc21b8d7b08ae002c1c3856d08de2ad43fd816911b63c841e784cd0b96013474f8ea1021e3a641148667104202f2026caf113e2236c4f086c10646130c195831b0b6623fa00dcab50ff605a457889e10362081c31a86c108aa0c8c261847880272bdc4b7812913c22bdc06e86290c6a081a001c003009a2bb42f48e991b4a390c6bd8c85081e115c0058387002608342f983b1016e0c2419c8aeb15e6278444186850996048c788809115ee34440078f3f156a1fec0b48c9b034225bc79083cf099a16bc76681291cb201ac31a812502ae0e7c25384bb00b6349c1c5801b01da1dfc05d86671c96025c3a9805680d7278457b846b004e110c40d861500f21b1a02bce6100ad016e266862902ee056427883c6809b2bcc007800315d6278402640578ffa172a026c58f0362133420e85f90c6a0b6a001cda51c8635ec642840f08ae002c1c38013000608342f983b1016e0c2457581231e222bb422f809115ee2bcc688800f0dee3cfc06e8ab50ff605a464d89e11e420f3c26685af1d9a005c31a89c30c520494693839f071603b405d8e4b0cd20f6c00d83d1009a3a6404b85cb1d3e1f94220865103be0dbc0b182a4809b2bb4342888303422bdc3fd89e10aa202a441085910cca04440878667092e18f409583e90939006e6d28c9b15da34446428aeb071603b405d840f041a17cc1d880b71c86392c3348d7b08ae002c1c3830907b6048c788845f03423cfc72c8e61028a08cc2e58e9f1d3202a42c8811103860a9200bcaeb15ee1fec55a81a1099a3b341e78f211b4a390c6bd8c85081e115c0058387041a17cc1d880b70612048c7888aed08be344479f8169193625bc4f0873304363a6419c801b15d62bb43428883190a048c68889e1036619440ef836d002e06b200dc0bb1c96025c0038d27040e148c72c81651d3d001e2668af7063a081c00340178b220f22003c20502860ddc236818480070244579800f15d6163c0d88f3f01ba004c64d8da51c8635ec207845700160e1c57b8ab50ff625bc4f08f21079e13342d7841d02223b3431a85c30c5e18c43998207028e12dc12c860715362a5474c8e591e2227cc4f680070b1e133408285af063a018c23b8637085a01b417880b50f6203040ff80030036005c107813b009a026441388450c2e18b411181d516020d7c10583790a4e0d240c884da800f0c7c2f983b1016e0c2419c802f0176392c04b8e610a463a7c1bb8809065e001a017cc851a4e0252009c09115e6003c5758013005e0244579800f15d62bbc18e8af713c203740de86290c6a081c25a8142805f2bbc2db81bd063a12d4266802d0c6a0b8406c888e805b2bb40d08af712de27842c38443089e1534096887680272bbc18e8af7034225bc0098587003e00b2007c09115ee2bcc02b8f3f0c6a326c02d8af1086e395c0078eab1b4a390c642840f15d63c841e7807315de349c18f85f306420e1c2b6802f15da3444091838b1e2203b410b80b70f7611bc038805b15e210dc72b8da51c863214207800f01222bdc02b863515e601cc18f85f306420e1c2b68c9b15d600bc5768d111a4e0e2c0768217016e1eec2378aef02463c4422f8883099a0f3c7908f3f0632236c4f086c11d9a043c20c86670d2219440ef806b074101c62f48e99022e169c2b98ecd08d101ae36c806a805f133418c88db13c2069c336860503560c5401780d90dca12ec04e807080e7133430f81bd0eaa189c29883530dca13d436740718e5604ba02bc00f01660c6464d8af300b62bc446d8aeb13c23694048861f00ae01cc57684cd1d9a020c69383250b621974038800f01222bcc02b80731b4a016c64d8ecd0106349c18c80dd0a5e187c059826f064901c640387730e2e01ec07980708107395c57884371c863214207820d0be60c841c3856d15da2bac4f088830d0a047c0fd8f3f099a048c788845f1a220f3c790838b01da085c05b87bb08de) (ReplayFast.packedGroup 6 0x236c4f0868115da1a1443c817b14a201cc1ec831d0e2203ec153810b0ba204c43a880f5072a05543f686a9074e1bf2000caeb15e600dc57880150046000c18e81bd169e08f446d89e10b62012431a8bbd15822b14066814d0002137c4f7807705522bcc01b8af111b62bac4f0800d15da07ac342821107b222040bc81c906560664332875f00950126575800d15e600dc57880150046000c18e81bd169e236c4f0836500422bb4301858f055205c41fb81f708960b540fc887b0c4a06fa010c0730421005600a8eab006e008c7668003046a35ec5798d67081e34a425e8d6f1b4a2bc401081670cb23a6408b82250c9a02dc2d3862b086e395c04f8e43070e15b419c857304823cfc7908368806f00dc001823d047e18741b3403780062bac0068af3006e012457681b1047a08fc23185af0f250126528807304221bcc03d404581aa012201cc18f0c3900de0018039059608fc16982d9047a0b5c57780630b6e118c1ef8037111e15ec0e980610e5d00de57785b70072000c16c82d3047e08f423187bf0596018c16b8aeb15e61be425b89e115da1a1443c84c7006e02840558137024d00e6577800300722bbc001823d15e600345758a5100e216dc03184b70cee033406e807b06e100e6576823f047a118c0de85b70f25009e7908012804b3aac22440158006090400a8af30d72003200ac00315d6090457b803915d6000c121800d169e08fc1208af7004a2bcc00a823d08c6009c02281b100c901162d784630aee137c30e403995e20144011402d95ee016c243402792de278455a88db055a0784103812915da16bc5608ac501ba20c42c081b10ec21cbc0c9805f0cf219cc0cc8444804b000c1208af715d62bbc0128003048600341208af3002a2bbc11f823d112e137c066402580a22bc200acaf712de2ad431a87310aa9004e00783ce8007000c0488af715d62bcc56586f9004a009c00a88751002169441c815711b6004c5784027804a2bac0018af301222bdc565802710ea2004550814b0b4a236c57883770071009e575809100062bcc57b8027004a1364045402795d6024457b8003004a2bcc26c8aec804b2bbc575800315e61be40488af71596009401e81bd12de1334381802c804b2bac0018af30df2024457b8acb13c20034012804515e2236c01383d304ee0d9404588db15d6000c37c89e101222bdc342887914a20a9c3a285d101be244c2ec803a808b2bac57989e101222bdc0018acb0df22bbc012801d00c612dc00686b906ee01145758af301222bdc0018025001a236c1e9891507b2022a022c24d03aa055c22184090f660ff41ec808a804b0034001809115ee2bb4528802500062bcc0068aed14a22bac0488aef15ee06f437c831d093601ec1008784804b00dc57840138b5e182a002ca97149a1242001c09115ee01ac31a805715d6000c006801315da2bcc0398da50c5e18c45a38ecd004a369400180131a2202445768af300f2020c02b8d7b1e420012012caf111b605ac64d821115d62bb40068af10062045c755840f1ace0894688840b0c9a02dc74c85a71c86395c3dd809f070e0c2421b846f0ae608044f0868514a2236c0bc802300e634a41c5802502ce3a7c02280b30b62187c35581c1042a019c03a8472808b196c6bd804509f208a479f823680eb072c41840059c860014725840f1ace0894205864d016e2bac57b800d14a201cc2ca883100f639643dd80e30ac2027c1c3830904da15141bb84b708be3b3475580851d9a055c2a18074810b0f946938093075a3cfc1b4408380ae0c4a03cc06b15d6000c006801315da2bcc038caef00c612dc2db8b4714a20ddc25a80cf08c61e140da83e280d72bcc0098aed00060034575807900d62bc401181eb037a0392035cecd1936004c576807908be015c5758003001a2bcc0398da51c86103c6b3809f070e0894688840b0c9a02dc1848d6f14a2024457b80711a4e0e2c3228e4b0cd20f6c2a283131af616540708831102e158438e830b00f63964049806b03860714152407b93c2236c3a28915062901e602b8eab15d6000c006801315da2bcc4f08da51c86103c6b3809f070e0894688840b0c9a02dc1848a5101222bbc69481bd03460e2c76680e501fe3cfc64d80251c9619a41ed854500f22bc40b388db006203c42b086590ca63c842dd407995de16dc33b80d9063a06f4073839d00f501d632c8f3f06d101ae79f81171d560eb4053830706c214040ab80f680af024457b8af312de2bac001800d00262bb4039807501222bdc55a8aeb000600340098af300f2015c5788aed00e627845288685040201940ab839d0bda05e436580e500d501965788377096e2bdc2d78aed00e627845288685049a0f8412f80650e5e077445082530f1e1a4c219808f02b501ee0ee82e105be15da03cc05701222bdc579896f15d6000c006801315da01cc5778075037a2bc4213839d09be179203ac635003e0b3a039ca5111660e02038c1bd000600340098aed14a22bac342867701ca036406d83c70e5e05d42e4889680d72bb45288aeb0d0a2bdc1e380d1142e289430a880f0659016e5df846a80af2bcc46d809115ee25bc57589e100262bb4001800d072204a431a80dd0cee0ab45774021801a2bac6c1800501de1eaa009caeb0006004c578809115ee008c0288eab1b4a390c2078d67013e))) (q (ReplayFast.packedGroup 6 0x422b840f1af6002c1c3856d067215cc57b80090c6a2bac57988db13c20d9464d8ecd00060b441218aa1000e3cfc689840b0be6146c05b80b10b1e169c351862b010e006c00940159d56045c0028e991b4a32142078aef1a5212f42f9851b016e169c3158af1086e395c721800108ae35ec00583870ada0ce42b98ecd15d6326c00a8aef0b620014642840f1a5212f4578800100123b3457988db15d6278464d800305a20b241e08213078a005c34081cd15ee2a847908af115e6236c4f081171d323aac31a8da5048609a41338f3f044e17b41af8a1908ce111a00acaed1a220e2c07680bb02ce196479f80268013000c11a801d002a2bdc0048021000a0004001801d001200540128af280432bcc575800115da17a406e81230006090c55a8169000a2bc41d181fb004100960d8824315ee2ad40b48af109d6115423c84c30646104200ec003046a2bcc5758001002a007409183cf1e42001457884371cae36947218c85081e08342f98321070e15b428d80b70f7611bc0048aed19363c444418d111e7e07ec13d80a902ee349c1c580ed01763b3420c401d800608d40d880090002000c1348263004a00145788aeb0006000400481b104c60974018858f099a1abc2bf81e3003a046a012c58f099a15fc28486490856145428b841b03cd0076014809b0981005657780010012005457782a8802b2bb42f480dd0ced00260018235003a2bcc5758009000a2bc457b896f02521bdc06e88db13c227c40a48f3f19363b3474c8da5086e395c00080030486390c2078d7b08ae2ad40058169070e15b419c800f00422bb468982a9081600bc2f9851b018e169c07e80148043133457888db0042130c28f853f004a013430a87c30f820eda012c1b10b1e0b940ec83b480432bc44f888db06360cac22a8745009a043c2d9400f801e2bda00ecaeb001200145788af700a22bba00acaf701762ad40b38e9f02061c741858459001f2a842da832c8013000c11a8009022e3aac790800515e2326c7668e991b4a10dc72b80011c86103c6bd845700160e1c2b683390ae600545768d13081617cc28d80b70b4e00dc79f83cf0552003c00dcd27030e196200ac1171d56001457884371cae390c6bd840f0002115c00583870ada0ce42b98f211d9a2bcc57b80071e7e3c441e78461006e169c05b83b10be60c7c154820c80132bbc00d8003000a2bc457b8aeb002a00240e78001107e2bbc642840f1a5212f42d881bd063a326c57988db13c23b3412188830caa1d3c00b8aa1103e09a411e80cd14a217b420180a3078a0ccc0bf82210765006e57682a8802f3a646d2840f0be6146c05b85a7006e045c7558af1086e395c7218321070e15b419c85730e3a0c2c03e401595de092412581c10eaa066a004c1171d563a640028af1086e395c6d28e43190a103c5778d29097a17cc19083870ada0ce42b98f2115d6326c7668d7b0a3602dc2d380370e3a0c2c00a80051d323694577840f1a5212f42f9851b016e169c01b81171d562bc421b8e571c860c841c3856d067215cc766871d06162bcc46d8aeb13c22bdc00080030486220c79f8459154229443ab8009068e0af200acaed1a260074109843d08821a441148167075a00942c58f3f0749002646d80f0800f000457588830d0a001457889e1023e0082002c0090c66001c000800515da00543a38af2802b002457b8635000e000455280030486152c0048003059218d4003800115d6001457685e901ba220c3648777048612dc0908af3066e1ccc27186210c5e18c401585af06ee01642998aef01820dfa004c0070002001457680090e8e2bca004c00306ce00241cf84c080132bac0008005000e2bb42f480dd00122bcc37b888304f602a426685af1099002633b8aee800b2bcc0018241000a001c000800304862bdc2a88aa509c615542fc4005800600145aa8251049e06c40be40058006090c00080070b5e06c457b8af312c62a941bb801b0e6a12dc3108793000a01a402a4007800e09040014007800e08d4001400795e60004575800915ee25bc001801515da001c26c80350c6a0b5400f8016806b000400a8aeb15ee2bcc00380030486002455a89e10b5e1334092839f073a1302003caf300122bac4f0800315de00d431a82d5000d00d657780030a3a01fc0678138802b06c400185af0f260e7c1ce84c0801300241b3800316a6092412586e50029002657b800115d62bcc0048d7b081e115c0058367022e3aac7668e990006390c79083cf006a16bc1b3800303621e4c1cf84c0806b2bb46888123041a136422f8f110be6146c79f8da500b2158c05b863506120ce42b98461006e025c05d8803071608f40668d2680132bac001851d00fe0d9c3728aef037a018c2db831d03fa0f7c25b8af306ee00d42db84cd06ee0cbc18e84b700120d9c37280630b1e16fc0c7846307ba10b40c1862f017d00d6576803911b6033c216806d08c600d43d783fd06821d1201cc03903aa120c0274005873e001423140379d56045c3154015815a05b2002c07f0e9900060008af70482000a000c03715e22bac006800100622bb457988db0046000c12080450c6a0aa2000caf3006e2bc446d800115d61be44f08003001a001414e8aed00460b641544005800200dc0118003000a0b64154400595d600dc0118af3037a003400286f915e2) (q (ReplayFast.packedGroup 5 0x1a543cf80ab061d006e36585af15ee05cc0ee802680130e4c2cb81b10d620cec351400380022bdc001801b0c6a00941a8801f0012004200fc0010016008a004c009002e048c575400995ee000c000801b00b9000e0128009004600040014009803e2bac43a8af7100200945788009002d007e000801f002313342c6835d06a2080403786030e7a0b04365816f050609f413a826309ee004406d808d09120bac3178646803f00a40008af315ee1fec2778aed0362165c1a8802515e22bac13582010c5e007c57682f50362165c00880db00820c3404486710dd20a14141827506660bac1448115023204242eb8471019620a200fc4c10056066c3978047039612a40af8831066600b4472802f15ee2bac204801e805f00bc2588b27023a201c4f5844d10d60d5c59185fd04f20eac0cf870d019604cc147402f8f3a1ecc292819f0afa0ebc1ab402d95d62bcc57b87fb09de20c40128af10076278413b402b95da080417a832880532bcc0128af1002e0074575402781021b2c0cd859100be19e434483c6804b00040294021872616bc010401d95ee2a843fd8883003a1d5c35e829312f6207c412802c804306bc397870c803b2bdc3fd84ef0421006e5658af2802f2bbc00080038b62163426680030d8d005657989db15ee258c09e400b837a109406640078b6206f42668422800b034c57b8af3066e258c4ed8a09106209da001c55f05c500060008007000a2bc457580030aba096a001c00309ba002c2028611055d002e0008aeb000e00141c18af0800700040038aeb000a2bc41c18af68003000c1208af7000a2bc40008007007a2bbc57588750006090c004caf311b61692003c003048200145788aeb15ee002431a800715e627841034007800608d45758001000a2bc457b8009000e2a9436489e70c6a3694001824309fe2bcc76687791936236c79f8ab3008a208c00a8f11000a2bc421b8e571c86000422b8c85081e35ec00583870ada2bdc00180171566000457586c913ce0014578800304861a14441877707860e14316837b04e61c8c3a787a106c5005e689840b0be6146c05b87bb01d602ec00b81b2802b2bb434288830eee0f0c1c2862d06f609cc39187290e9e18f2003c003046a005474c800515e210dc72b8da51c86000422b840f1af6002c1c3856d06720024766863515d6006c74c800515e210dc72b8da51c86000422b8c85081e35ec00583870ada0ce40048c9b1d9a18d400180071e223cfc05285a7016e0ec42f9831f002e062200dc123041a3c442f9851b1e7e02dc3dd81a8802f19440ef82690bdd001e7908015022e3aac74c800515e210dc72b8da51c86) (ReplayFast.packedGroup 4 0x488aeb15ee0014003832715da000400182810d722bca003caf7000e18d4002800300022bbc2d884cd0b1a2bcc0008aeb0df206f41cd857c800f2bcc57b80051596000c0008aeb0df20e6c26685e70ed62bbc26c8aec800b001431a8009000e008c00081bd0b62108c26f801e800f003457680010006001431a8aeb00122bc40038af300160042003caef000d002e0fd800a801b001431a826b000100260028635000208041a8800880172bdc55a87fb0342003a002c001000a014c578400580062bdc5798aeb11b6095a001c00100062bdc5758005001a014c5788465002100160018001000a0d4457b8aeb0016000c0008af3000a3cfc1a882010d96103c6b382251d9a045c00b8eab1e422bdc5758377062616bc1c980211af62bb4688820d08be13643268d6f1b4a02dc6c1822d001218d410f801506763964021829908fe349c10e8c9b01860a441de80b900321a3c7268561075a09b42b9801280172bc40118465002a18d40054009872616bc25b86cb03ba15ec372819b00be00cc1dd8182800b2bac00b812315d600040018af700122bc423287fb00ba0012004caf70ff62bac0018001153e2bcc4b18351002e0ddc25b85af0726002457688830eae080400d86350ef200742668621007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000020000080000040000000000008a004a000000820000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000020000080000040000000000008a004a000000820000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000020000080000040000000000008a004a000000820000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 59, 85, 87, 90, 101, 103, 107, 158, 183, 205, 230, 234] 0x440000020000080000040000000000008a004a000000820000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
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
