import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdb5af24a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x121812)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x19224444809) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe75c738c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc4d82302)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394568a5)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe0dba24c)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2b45582d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ce394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb4561234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xee5d53a8)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be36c6985b)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2bc5582f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdd5b3364)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc738e3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xeadce252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe3dc037e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x133836))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2b45282d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x124898)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744680d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb8569236)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf25dd256)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234466891)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2c45788f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xdc5b1360)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1d439863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10813d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xce595242)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11e23445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1298a2)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b635c69893)) (.fork (leaf 0x10216d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f841) (leaf 0x114621440))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622bc568ab)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe2dbe24e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102175) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b45288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722844c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4246)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb6565234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x6a054)) (.fork (leaf 0x10f1a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021f42e83d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2744d895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x111197) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xecdd2254)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xca58d240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe5dc4250)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd95ab248)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239452865)) (.fork (leaf 0x11718d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15629c51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11d80a)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1101d9)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c436851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xcd593242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19226444809) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1b235c6a8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe7dc838e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11f88e)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043f879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c578a7)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12781e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2b45582d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10e1ed)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd4da2246)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb5563234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12b826)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x6604c)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021f43a85d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d197) (leaf 0x140850))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd159b244)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x116a2b)) (.fork (leaf 0x19626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb155b2b4)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12a824)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x120890)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x101163) (leaf 0x128820)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10815d) (leaf 0xd85a9248)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb956b236)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x15629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e434839) (leaf 0x110619268))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdcdb2362)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61d439863) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d239c728e3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2022043c861) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2ec578ab)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x148689510))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe35bf24e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b899)) (.fork (leaf 0x10a175) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20230440841)) (.fork (leaf 0x1da2c45688d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd65a5348)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11b806)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844e891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf15db256)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc3d802fe)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13583a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744a88d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe05b924c)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac1782b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xeddd4254)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239c72869)) (.fork (leaf 0x10f195) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcb58f240)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da394668c5)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xe65c5388)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39462865)) (.fork (leaf 0x15e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbc5712e0)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf55e3258)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b846))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x10e1d9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x103145) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121892)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba36c668cb)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xe7dc8250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a626c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11f80e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3945a8a5)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe0dba372)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2b45588d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2744688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f891) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xeedd63aa)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12681c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc39833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1101df)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b235469895)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120810)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe45c124e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x10615d) (leaf 0xd7da8248)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb8d6a236)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c828)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234466851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x87)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021e43a859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdcdb224a)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b45588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe95cb252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043e879) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe2dbe37a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x108175) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45282d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22844c889) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb6d66234)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1422744c821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf0dda256)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f636c6589b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdfdb836e)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd259d338)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x112a23)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xed5d3254)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235462895)) (.fork (leaf 0x1de1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c728a9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcad8e240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba354668c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1458da))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe65c5250)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3b472865)) (.fork (leaf 0x13e2444788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbbd702de)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1662ac51883) (leaf 0x14a864))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xf4de2258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x85)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11d88a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b124a)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xcdd94242)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x129822)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2022043f861) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e81d) (leaf 0x144858))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe25bd24e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd55a3246)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12b8a6)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x6704e)) (.fork (leaf 0x10e1a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021f43685d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e638c69873)) (.fork (leaf 0x1422744d895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x110197) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1962ac45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12a8a4)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc3582f) (leaf 0x130830))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc9d8c240)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10c163) (leaf 0x1288a0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10915d) (leaf 0xd8daa248)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x10f18d) (leaf 0x125643274))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb9d6c236)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16629451883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43584d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619430))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d81b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xea5cd252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043c841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1722dc5a8b3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xda19426845)) (.fork (leaf 0x17a2b45288d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x124818)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da394718c5)) (.fork (leaf 0x15a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb7d68236)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc256)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635469893)) (.fork (leaf 0x1da1b43584d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc4581300)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f636c5d89b)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe05b9370)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xee5d5254)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x115195) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcbd9031e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3946a8c5)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xe6dc6250)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbcd722e2)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc441ad44cd943220fc1768842899710ec20444c99d1a3a72211c42319dd131e2118cec898b108c67544c3884633a2260c42319cd0e6e1cd8bfe897f0e6c5fe44bd87362fea25dc39b17f112e61cd8bf687730ee45f844b787722fba25ac3b917d912ce1dc8bea89630ee45f443bf877e2f4a257c3bf17a112b61df8bce89570efc5e644a9877e2f2a253c00b1785129620c8b78894710645bb449f88322dd224ec41916e512661198b5687ef0fdc5a3449787ee2d12207c40f167110762078b3687872ca420e83c31635125620e8b16891b281c30a448b9416154a23fca070a75017e504805e809b281402644778b1a27c43a84473861a0d6a237ca0f087611ae310869e888f285c2188445852e0b72221c5e30bca2892220c7ad12722412217c7ad12721f4a212cd031a0a0a6614c8a168847338c0008ce4884320244068a24882b053c50743f5941a19f4543867a87e72d3c5a883df8a722862047c551011e28421dfcbc706fa2f221dccbe517ce03be3168a0f01de18bc50843b197aa29445eb411b9802300c086c10d023628343268a0e87372fcc1c68bf4846b2edc5da8a4b1725002e0058ba51765002e210823508322dec1f38b6d082a2d741fb8b4d07720ec41df83df07e60e6c0058e9b1d322b72005c00b15d50e6e1cd8af887e70fcc58143df87be2c421dfc3bf16410ec61d88b3087730fd459f423588320f9c11983f7081e2e3c5c88b7f16f22da45b58b6116b22d1c59c842307860ee458c8b1b162a2c2411a8b0688472ca42e38b24884310641f3823317422e8c5c9841f17162de45b58b57169e29045a8441f97262df45248b7e883b10745828369160d10761dc8b0888332dbc1c28b7087cf08cc20a8b5a8467106420e83e707860ee45958b2d164a2c6458d8b15161208cc583441d881e2cea20cc3f71691105620a840f07ea2cf220ac3f71695103e599800316690fde5a0836f16850fd61d883e7165d0ec61df83b1163d0efe1ef83bf161d0f7e1f983df16010fce1f983f51d323a5c56d43f580162ba21f9c39b15ed0f9e1d883c316390ec61df83b116190efe1ef83bf15fd0f7e1ef83e71d2e3a5456c43e780162b9a1efc39b15e90f0e1d883b916150ec61df83b115f90efe1df83c31d2a3a4c56b43c380162b921dfc39b15e50ee61d88afb07720efc7488e8f15a50efe0058ae087730e6c57743b187620ee47498e9115a90ee60058ae287632bc41cdca0915d9002e5028ade80130024542800a872b0024541800a87270024540800a8723002453f800a871f002453c800a800f0024536800a800b001451a8006871b00145198006870b0014518800680070014517800680030004516800286fb0004515800286df0004514800286d30004513800286cf282c5038a2086cb28245028a1e86c3281c5058a1c86b728145048a1a869b27fc005434b93fa002a1a4c9df00150d164ee800a864725d4005432192e2002a18fc96f00150c1e4b6800a860b236400543038fa2001a180c7cf000d0bc63e6800685df1f2c00342ed8f92001a175c7c7000d0ba63e2800685b31f0c00342d78f82001a16ac7bf000d0b4e3cd800285a31e6400142cf8f2e000a166c79500050b2e3c9800285931e4400142c78f1a002a162c78b00150b0e32180068583190400342bf8c7e001a15ec63d000d0aee31d8006857318e400342b78c6e001a15ac635000d0ace3198006856318c400342af8bfa000a156c5f900050aae2fb8002855317d400142a78ada001a152c56b000d0a8e2b480068543159c003429f8aca001a14ec563000d0a6e2b080068513157c003427b8aba001a13bc55b000d09ce28f800284df1474001426d8a36000a135c517000d09a628a800684cb144c00342638a22001a130c50d000d097e285800684bb142400342498a0e001a123c505000d08ee26b80028473134c00142358996000a119c4c90005080600384c7000907ee00384c5000907de00384c3000907ce00384c1000907c600384bf000907be00384bd000907ae00184bb000106b600184b9000106a600184b70001069e00184b50001069600184b3000105ce00184b1000105b624f800882cb12640044143892e002209fc495001104f624680088253122c0044125888a002208bc4430011044e1c9800881f70e4400440f9871e002207bc38d001103d6155800481e70a9c00240f1854a0012071c2a30009033e14f8004819b0a7400240cb8536001205cc26f000102de1368000814709ac00040a184d2000204fc2650011027613080088137097c004409984ba002204bc0fb0009025607c8004812703dc002409181ea0012041c0f3000901fe078800480fb033c000407b819a000203cc0cb000101de051800480eb02840024073813e0012038c09d000901be04d800480db0264002406b812e0012034c0950009019e048800480cb01fc000405180fa0002025c07b0001012603c8000808b01dc002404380ea0012020c071000900f60378004807701ac002403580d20012016c067000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x26dc72d44a59cfa0e5473f44a39d0a0024743449982362e3425287e907ce2da208dc4a302360fcc24c411b8fd22d9a088cc010222300408d8a130ca6300a088ca0d0222300a0eac1d514211fae508862b0eea1c3a0ffcc8703fe32223f4cb5f011e2d82027c4f1140a013a3f3ca110c561dd428a47e5942a1f5c45884e30fed1f864d189a5105e156a3eeca151162285427687d50fed1f6614882708fa720743c647d18f5e211a3e7c4e70cfd1f36310869c8a4b208c29685248e0f03bc047870703a915ce2b8857306c11f2e16c82d50f8d1f2613583668f8f28643e18ac910891f164828abf120d1f0e41e8a188567283c34b82b30d351f0650880910f7f022c1b247bd9b4e36a443e8a188f77266c56489a288e70c2423941df83be28423cdc07700e206c23ccc7790b95033e19380cf065919e633c8a0c821b04343298a128f2f283c15882b90d311e562e7871b0f27176c1b3479182fe06041ad478d936623744d2475f8ebe0904506478b941a040c50680db02b204d23c4c1e301b606da3c3c0eb03a90fb60c0808081a7078c0bf80d3036d0fae1f583ed06c91db605380ab06b51ce61d783ad06b51c9e208841b14451c9650b838905c91c7e403881106cd1c7650c87b1114e20744d987108e37173c13d85ca8e2320fc50c45ef83c60772048c1d503b602442f6c1e506c917a62f685ef1449179e49d8937126a24e41b385e70bd22892382ce19127a386a381c87910fe0d9a380c87910ea21fc1b386b514491bf60d88a3f03691a5e34b8a0e8b4b12042d245fb91d20ffa0a7c52d0b6103365078a170bf610e42e082dd029e033437dc08306c9144e41885128de31b7436d86d98faa0d822fece63090e399216fca130eb60b7a291c71f0e362892288ca130eee1b7c3a5450f8eb61d1a16fca130c9215d4165c7790ac1054e52a8152806f24fc4a18a24806714cc50c4029804a1b6402085110de21b6402080250a1e0da401486f1004a1b6435e84db142218ac4e78041124e0a64171403185be285a014c6f1004a1b640208a1705c6144416f896b053200a4310893b0be500a650a8033141a256c0198029004e0094018803700061b643788a1700820b7c5068225142a148c29385fd06ce0bb421588dd059518be466862e8df330f462946f7990e07a464442cb942a00cc506802500821b642888a1705be25ac01b80270062148c30a86f905c60a644988029044a148430383690a4e1bdc37d8a1505961e7c50c89b1108d1bee1b0852d14311bde37986f68df31aac40289768def28341128a150a4616cc2bb857106a60d841878a190f3e26cc42345fd8bfa149a37ac64709ed1bce2ee85df0c591bc650786d9008200942fd46ef8f4a211236cc37f142d1b4e50986490e9d1b361d3843107fd1b2e4238a188d8f25ac33246bf84de0aac1b042d188660ffa165ca1505960b443fb46bd94221e042a486e50ac9180650686a50c8e180433d421d843a284a35bc46303691a0e32786758c0e17fa317c7850c5d19961ff8a7b080517e621885f888df10e4237466384ee0a742e846619c8e0e44724465d93da2802112c75b0ed60894509864d94ce0872321c60706c1190670c8e1b128e25241b3463f933e2ae44d2463d9af2363a31dcde3071e379231ace670c6918e618583528bd71c44508456b8bd615ac49645fd8a6628622fdca1708720b7a2ccc5990b3e17f42fd46378c0a185449645a38b4639c231ac5a31cdd18ce49b893514490e261c48a168c6315dc2d945078c8e189c283462f93d62802316c9cb138a289229dc7810ef21e1c29d8a108c3717f42e84615942a0bbc18087f4843f284c10f8a650435182e3ad85750b65181650a82d505ae1fd22feca8d0ba517ee2cc859f0ba117e61cb83fe8bef27b44e5877d140117d65068679057219da2f5c5eb141917ce4948ad112590bb615082ed06cd15ae2b58a0c8acb159450845f18ae214922f5c2c1057a19d22f2c60d06cd0bb650a82ed05e21fd22f1c6d10bfd158e4eb856285db0a8417645d7941a1a94300867e8b8f19243b686a70d3d1706507843902a116fe35386ab14490fbe70c83ef1c3516960c1845a8b4739ac1c98e6c8adf18ac493456d8f0215922b5c2b1056619d22b4c6e90dce0d822b3c4db133515964e785638c561c2229cc82d0a7115863a48ab90e9d157e2e58a990b9915763bc85750b95156e37286e306c1154e3ad85750b61154653a83548a8718ac507453b9426065c10d453990560d820abc157141d14ae5088711156e1c2a294c69715521a62293c5b1153216ba291c8c311620d5a112ca130ed60892290ca0d0cee2aa433a42ed85da0d9a285c75b0a15147e3d889b31201147610f8a1289ab135450c421b8436284a28dc8310dca15f429245178ef21d2228aca110dbe273c3844513905e0d82288ca1705c629cc16f450f942e25ac16f42e385c6285a247c393091d14363d287f68a1722c42c185b08a1328444e887088a0f0df436b86050bfd14164dc899c89f7284407281de89f3284c118818b044113de50786270d2d08960be822489eb191c268415182a2283a26ec9a31596267a26dc8eb11da0d8226bc39908b5134e43084d2862f22a44518a24862b0c5418b835a89ab133442184d390ca0d9a268c62711da17fa267ca0f0d422a9434d43138f5e24e448143118626) (ReplayFast.packedGroup 6 0x125460e4941892a306a251ce770945168e73485a28ca73964329493f9cae194a423ce55108d24ce72988468cc338c4330490f9c5e1982406ce2d10191fc6715880c8fd338a43f444c79baa131a262cdd3098918ee6e8863b0fe2377231dc63b1bd123f66ca88fb9b0223de6b788f39ab223be6a1881b884a34ba25eccff097912ee67e84ba896b33ec25a47f399ee12ca212c4c110361fcc67a84251a0d1fce3f98d149037347c69044239986108a255ccbf0955127665e849c900332e424b44c191d213044008cb71036332a400c80119b123a665088db9916236663a88d798be232662888c7987612e661384b18222304a254cbbb083904463f68111097212c45ec8bb9095104460888c048fdb2e9c264cb8117290fce58a83f2894b2c4c1f944a38992128c2528e828947128c74544c989921fb42528e808fdb128c74446618cc239143f68e3a8cc31984727480d901a390c3f68e38901b198472647e98fd239043f68e368fd3198472544c7898e1fc46f044c78c7637b2262c4c50fe2377a262c63b1bd5130e26187f11bb5130e31d8de6897b12f426184251a1d130e3f98d1c897b347c69444bb897612f42128d0c897b1fcc68d44bb9a3e349a25ac4b50976109468544bb8fe6346225acd1f1a4912ce25984b5084a342225ac7f31a2d12ce68f8d228847108c259881b19a512ce4008ce08957131c255881b19a112ae4008cde893b131424e881b199d12764008cdc892f130c24b881b1999125e4008cda892b125425e840f17ba12d224ac1111811107620e84bb096612ac5ed441d8222301a1f9c49d0fd20fcc24b841d092a2032380ce3d087638fa36bc8e70c121b5c2ff40338066149a074c87d0e0102460488a1081a30df408a80e901a120566d38da90f7a2052253ca130216129a438ca19136620d23e8ca1910e21f423e6ca0f0d4a1f32040c36f010a0202461ca130ef2184a1acc389111a0d623ecc0010fb11f3e50686a90f9d19d650989f10c2514961b785248ae30dbc2b885248cbb0df433a45ef86de023404043ed86de0fb22f4ca1101ca17ba2f3c935126e17a42f34009801219720a7c57b029d18be004862e8deb1bd450745f186de17c228dc36f0a3517de00485f6885f001421744d186fa134227ac37d09e91e765db85e11769128621a800907061282027c04f142908862d98a910b7104ce509821d14b60882098ca0d02622934099450791da141a2e3c5c7141d15862b08a12814b0e14052469b8d36283a350c6a1141d1c3e3878a108e1b1c34508470b8e1628423c7c0070f1d1a7634e8a0e8d3f1a7c507467f8cfe283224dc0010f390e461c8897687270e4c4f14395872a126a3a5c74b14251d1e3a38a12908b211450c484190822862138c00104e1122e047848a9087210c50c4519800614623ffc7ff14291ff63fe8a1491670df40684645871a1912454c36f010100be1b4802e81fb0e3407e4137826e2832451c131141904b60968a0c912f04cc5064135826a28322ffc37d0bfd07660ec8a1083b7076c50841d783ae2842133c00704cd07760ee8a108cf719ec506467d8cfa28323fac7f5142919de33b8a0c8fef1fdc50a488b872a27ea3fdc7fb14290b961728a1691130b7450b4887801228023a6c74d142522161108a128447088c509474f8e9e284a3a4c749142513ce3a28a12895b00242504047808e28542798a0c881f12b42078bbf176a17845db440f974a103a43dca130e8e2ab43a5412f825e283243bc9cf0dbe1eea439c7590a6e16d21b6c36d114e0d5a305c4ed0c1521be4f883528d5b30dc3568c3890db0954281814d0d4121ae1d0835a90d30024250446b941e1a942354867941e133c15986a906cd2176439887b144920364068b26881f103c5d646538ca63982423c6531cbd0fce1f98b528fd31fa45b1483f820e043c239483d94321ec445d883e8d331a6450747f98ff2285241bc1b314a606da41aca1906da2854418c7b1108d1c666438719191120b66d388671b5120ae35d817106ce00141b2481b999209546634819992a325c6438c8918f629ac639481590ea2892384c70914211e0e1a98a4706b91dfe3bc87448c2716343a2443b8876285a0aac155141d16f6431885f1449165e50881e103b915b6509810b045e088a284ca110a9e142226cc4390206102a257c4e50fed09563bf8a1304aa1e0c50844a7942608dc10e4499941e18ac34b441f8216087220cc0e10df90f9e50680e1047a04ba1dfca1504c209a43fa42e185c2285a1dcc36909b10386070861314190ec62b68a108737207c40d83608467355417f8d568237229c50a400b876212bc1cd83b907ee2f8c1df84990236002c11983e708322f0c5e2841f094e2dfc5db859716a1129e5ab8b6b094e2dfc5db85bd16c1129e5bc8b6716ee2e345ce8ba5175d046e08d8b87094e08d45cc4499894e08d424c8b9d1762002c5e244af822230321d8cc21183e12bc60783b1182112be1fb8bdf096e12fc24fc11118150fde257849f081e2ec41fb8499173d127e5e0840f174a2eb2207c3f717362e6420f83c317050fde1e1811b17110f0e24f881510320fdc207880d078520661f98b54902b1fa45b2480d942e20345928503164520365078b2500ba2c8a400ccd5000e335a3f9cd11000a344a3f8cdd7071237623f6ca151c6a257471946539cba))) (q (q (ReplayFast.packedGroup 6 0x1c4259cca910d952cde17882eb10812cd62ec85450ba11ff650a87fd0ffe13c44ae812e8be315242f84b338ece13b42934b31941a256c30885208ff31fe417587f685270a4c13848bf917e2862597c54f0abd14a62948a0e965b283c35286210d312cae17489269653042c20b8400964f0dfc3c14b259366286230fca0f0d4a187c3504ae79aea36346cf8ae6964723744cf4a8b95161ffa590c2f506c92bbe509825115dd2c7e3528366963b1a9c34d43ef9c3e38841f78e0b1c191e863d0849a9637383470e4167986e059c61c441d990e1c8464443c38d5a30944154235878608d420e4b199a6a3522360cc370d8230e258bce19129e386a0b0cc3702c230e258acda7068636a253bc485052e0c9c53b83329627283c310892f05821a7a588c7b706cd2c3e24f84be95f7283c24c862b15f52c3662e8c64961702745114b0985320cc215fca0f1422187c38782bf0d3d2c1e1448366960b037c0d74b0388c2116a580cc870e463222381cda70e0636a257fc6cb05421c420c9c193032a0d6a57ec18703120d6a386cc370d6630e215ac9d10a9e142415a870c95f7097434f4ae7935a23f44de8dc3138213145734af9811e0c9a545ca8b0ff9295e508871514ad2bde2ff836095eb04345064af39b3e36ca578ccf114ba33ca577c11904352bb6218840895d7016c08045cd84c2091c2e64ae981fa0d92573c9d31bee2b7c572ce0315c7384470f4ae18232283a56fc90f0fe2168c499849f0c6a12fa134c25f04d2173256ec71706cd2b6e323864b06c12b666328c7a95af13941b04ad592020af448444df89be0ee215bc2c3056e1c3a569c5d5152e173a55fc7b104c71fdc13187fe956b13a42ed85b69567134c1b387ab10892ac60858aad882e10022a3c5d90a8e1742554c41709b12a7e50c87b113861c42542ca1509da256c3fb4a838856102a540c8b909da14dc3b385b094ff04641ff4a79823210e41ff4a73942608b4125888494df2844315854f13ae1c22525c75b149529b613482630b65286e2ec85310b69280e4fe8a1a8397280c50841c98392072c20a4a6989022842532c0a9015a0d6a52ec7b3143107660ec8a5503b5296e1b08a3b0771295e311870e94a3023c2e54a4f8eae292e3248750868b0d145124a49941a228c527813685a3040c1684a478242048c2394a458cb2042c279474b89e62aac3a54a4189c60ee23afc75f045e1d2a51fca1103c603940a94a3b8cae19541b04a398cb2100251ac10706b528ce2f389fd09ce0882518c08f0b9519ce12882268cdb19cc33787c48ca3194432783608cd319a43368900945f283c26786ab0d4e18b2516c2a5054e1e3a515c4e50771278e18680a913c528a650881e501160762151c28905461742513c64f0cb9288650c87b111f5287e29985d90b6928762c688ab0a6617643ad85b49437242448387ad0c1e0d9a505c90705de2402457c8a5115e18ca504c8df11c20d82503c7a70935280e2a287170bd717ac553870c93d302bc4f44a018902121c4cd49ff846202bc0be822693fb24e449d836683bb04640818a0d021a143a0a9ca1103ba290c0ef4151941e054c0a849fb88022974204486b873e21aa4fcc06906c927de12782591445040601c80ad020200ba0cdc777142106660cd819906b527d612a825109e527ce0ac815d06c927a6128823701fe089a4f1c08d010a0fb20f6ca1101ca07b40ec49db917628624a1c8e511ce0d82456c8ad14310b4e16682d3124d23f66da8d9b1afa361a13cc27911f7286445387108b2b284c32b859509e5201e4038a1491ef37f470744c39be6373c26148f39b5636f2477cd831b3923a66c18d9691b7356c6b848d99a623512400cd311a951fce40087f291af323465148d5991a32a2469c4b918ed23466308c769193318463e44b18962314a088c111185d231e60a8c2e91070444614482b982a30a240dc4c111fa36b2260c4c111f63662260c4c111ee3612260c4b311e635ca259c49711de357224bc4251036351a212c425092e12cc2608cf8884b109469944978fda125c4748cba8fdb1a0c46d8ca48d07198446c8c8e8cc312e446b8c78897312e44648c62897312c44638c54896312a425c8c3e895304442588c2a822312a40888c168c2f0e2446845e38d6605a441545599426195c3bc85890e89155e32a88e106fa189c30485e28a7f0df447386e70d05132646a853e8927276c2ac449193ea234a244c9f50aad10fe4f98882871727cc30b437787160dda143c38b050d015621f8054850b12241424177892605da031c49300c511a6248846888531244214428189220a021e1c3c3128510761e18ba9083a1fb45de44a9878612a42648baa8ca71984329493f8cc224fa487c90f127d278670b8e2493bf385471249dd9c2e388a4e9ce151c45271e6fc8e08938337e470349bd9b8e131a4d6cda51b7126466d18db8931336946db49879b4636da4bbcd791b2125d66bd8d8e92e735446b349719aa635a24b7c4bd1a79108e657842292db32c42114965990a32624b1cc831931252e6428c9a9293316c636400b8016312a4a3c00b1891250e5d484a88787250c1e18b8492872e045cb44a39cea128a25fce73094512de73a8e78893f39cc73c43f787ee30ca24ac3f71861002e1fb800b1869103e24a8c1887ef250c24f84bf096e103c1fb8be09287) (ReplayFast.packedGroup 6 0x2c45f246b594321c0c35c86b510290906120876b14190b7650b892f125625ac14c82dc819b1704066460f83e2183a3d1c7b50f452d7e0d68b5e9807063458e4c01875e2dc25f8c231015e04643394b4b91722fc2325ca130ef22d2a2c5c64b0b151f3e0f887ce856b0ad45084b9f86fe285a59cc9b311ba2672233c9b708cd2cde4178b9e9087210c50c4a05832a02c418685ee85d70bac50c82f116722cda3a5c74b142511fe1ef847e84ff2974502827e84fb2974502827c918f2504463451b8a9a146a4a3c94714212ffe4e689a497fb21ac2004bfb937226825fcc9d113412fde1d483ab06b52fd636a899c97e70e4c59e4bf18a6e1ec44e1884897df042c5064bed8f6228525f5c817139a2c8a5f4cdc309892f9e02d802e97cb02cc1ad460f93fa183c48143a596560d9a1d1c3a3074a0d6a5f1c0b111512f863d88a8497bf26f44e04bcf95362f3c5114bdd895212c437c81611845140e4168a1880bb01742818a0e80cf019c03481b297b736bc5eccb831b7e18ea5ebcbd309e507660ec8a1080e701c403b81b280db01b403981b297ab16d454385b6963f1aa458f4bd38dba1b6c1b04bd1937e222a5e7cd5505fa355a3d1ca090f46126a54dcd571aaa0be450b42fd85fa285a479c8f309851b663eb86d88f3703cc3cd836494d3284c2798a9b0e9904262a28a68820b0414084835a979b03cc1b2406f835e01bc0da4bcb942231c438c8bc998f63242572cb8115c904e601f815d027117b60f185ec978f183448045638ac62842414c82510520d822c9ca1313e20d842b4859309e5206664b881918e231ea538c8dd13fa24ba170ca1705c229c40184bc5939a1e325e1c35b0eda00ba20ec41d16020d9a5e0c8b109da16ca3c3ca11090a1e1a28bc51714251ca6643872919112efe5068237114505be1a0848e82d705ac0b78a22977b2e047014bbb8a660d9a5dcc3df11f50cae1968a7106552c263dc8b088a1f284c328850e976f1ddc3844bb585320a5c5d9c931154a24aa2e0ca17141e016421c8031008a17025d8c9b311ba2eb25d7c7590a6e16c22cac59514252eb64818aa112112eae36f89cf134d2ea643f89fd174f000c19e83648ddf286445386ee97471ee424d4ba190f6283a5cfc8e5140d2e7606a8b9b847a06ba503c7d5140d0bee17d8a22848b09140d7450b89da142a2cac7750b292e6646e89cd134d2e5e3ff826305e20d9a58ec9cf13351dce5078773163905c645c8a1882d330dc61c816902e20d923c9c5d90f252e56097809311451f864e787e0952b173c54a85d2972306bc04a81b281eb03d41b24a4f8ef2293a4afc95f0805017602e8a16971f15e42da4b8d821204ba2b3c9cf0acd2e2e5d282348a2f163428b4b89871a0d9a5afc943140d1ece50c89b90f652d3650c8b3910812b7e509858313e221ea380c7011c2627845af8ade969715d43a74ae78e022d2c5a68d651aee357c5734b878e022b7a4decb4b1379130e5a68b4b09851fa638087e88c772d2c31d4941894a25023f9caf10fe510962528af107e610946a544b595e212d2341c4a507e61a0c65444bb95e212ea4b7caf112dd12562528494881f1294207411187e6129408843f7894a0fda24bc4a515e20fcc24b48d3894a0fcc4694661894a0fcc33044c187e62bc425284c089670fcc2528af1096635c2441c3f3094a220a3f6c4a507e61fb25c2c3f3094a1a0c65144b1894a0fcc25844a9894a0fcc2544235894a0fcc11a44b9894a0fcc25c8c7c9293002c4a4490f8e02243a329c7010ca524fe380893e901b1c0440647f18e021fc24e3cb4d138d27065a689c0898b2d2c26244c7969637242634b83969a37d25c0cb4d1bed2dfe2bd857f06c12306460888a81d703ac459429586b611cc14a832696fb04bc01e81348eff1dfc5094b7b821a042c5064b7994320d845b987a50e212dde090812306b52dbe37b8c948f9f07cc27f87948e5728343e784e70d522dba394c72b0e520d9a5bac37f06a52aee36d86dd141e1dd431582d306c228ec11c84989087210455d884296e72084411836096e3273c591c9b3164519fe506867f16df2a8433c4b6d887204741ff4b6b84aa1e040ed433f990e07f46444337866e0cfc5114b698dbe27444cd4b679422273c315870e8bc32edc2f08bb496cb2df42bc8b7e9557038430881b68e8b284c36f8a130a221ddc555874496c723744fe890696c3284c08c825104452d7e3828e1e96bb1ebc1b3494d9c32253470d4b5b87e6129425486f909621ab46124b59880229f4201408981121c425abc08703ca06da5aaca130e921d342c4856896a735046b28b519a922d266958d34968f358469588d8955f168c49986351691251e3858aaf0e1104ce0578231026515462a88356801712944a38b5118462d3c5a3800a96a312540054b4f82c2303a5a6cdef11c637c2252cbd501c22f5a1f9ca1507e613c42524b4b9b9a22fc6e54b499cf6128a5a3c40f07ed2ace5598a189457042c218840a8b17162c2808a2a968b1ab4608494f941a00e420b805781be04ba014c057005200ba4a6c94f129a0d9a07bc0f901ee0cb25a1c37906bd0ee62c5850107711e7e3cf87b509352cae595892e96830a5c1bf8330967f00e401742498ba209242e54a8f8bb613a455a8a8f0b652cf62ee85df14492cee2ec85450ba91ece50c87b30a6e)) (q (ReplayFast.packedGroup 6 0x2e1e2fe8b8691b7318c46d44258dc22d945c084248d072d94370868292ef318c4bb463d98c618f2088cb650221125e5b286e1092d234e5b286e111a519865b286e10cc1130663186e116ca2e04260488396ca220a3f6cb650dc21fb25c2cb650dc22e12258cb650dc212c2254cb65095108d65b282348df31b8437c44b98dc22d9425c49498dc22522005c6e10016316c63745a38bfa168a31ac5fd0c6934c66318d7498b31b8462c4c578dc2315a697cc631aed34a645c84f10b612a7e45c8a9e82b7056c1334add8c4224ec56047158e2a2b7206bc0d7116512ce3708c6316ca35042594aaf8bfa24fc55749e9832627a2693c6f718e10aae50c87b105560d841cd826f14410aae15582af120134960038a229a47324c62e88d0866b0cd41b24d2193662862606c6091819347e3708b6511061be45a784b09a3b07d451148d591aa127268dc9b517e934664db83d30f62242268bc83919b501d603a804317990e1e1c384ac989f025c0db4c4d8f62336a5fdc81d17f517f62fe8e6313b239922fec5fd14212066640881896df1c7c50b8431052e0dfc17245b994761de43a841fd8b6a2a242dc41f983fa07e41b246e1989a0614627418d942231cc63f8b6e830b063450986e1030a2842403cd55100e355a68aca130ef21d22689c0ef02a534462f688369a1f12046714d0d977a3842685c939121128d60878a349a13235c3f94d0791d223ca682c9391759340e1bf8d01865e290c19842d785ae0c045d94cff98ba1bdc6328bc899fb037c67c4cfb85b20c0c5d94cf9847a2d5a67bc0e1120533d6566840286330c641a94cf381b20342678ca1708722222677ca79142d33b65b28ba50bc212a20efc5ed03bd2e2e5b28b8a99d7319c63d8c8e85df0b541778bb299d31dac6a64ce7943222e429b87c289972b342654ce586b602341934ce3873a0c2c5814ce194321f0c563884099bf28641ab835311760c3c3654cdd873a2ac266dca19114e1b2a2c5c7d70b152b064968ac1125d336607080df1201335e08a811d06290dee1bd8cd586c60d5a669c9fd0c1a1f12537ca110f0229ba668ca13045e284c0c5841e971b283401c8b8c97130cf443c8b889483283401f8035025916062c08a40999f284c36a887a999b12746488ca6999701ec0ea4cc997b237fa663c17d0445330e50c8537198518ee5c0863b094a2bc41f9881b1b8112765c0849c8fe72e043f944ab970212aa4b6cb8112d9108e5c08422892f2e0424b44b3970212ca661ccc31431331650c83df198726e43884cc195fe0d9a65fc9a9167932f62bb88b111412e265c4836494170a2c1384083810601fc09a49e19c162e0c70889e1170e251e3828e1e8daf28443c0862b0a8a251a312c6250dad1bc63eb86f08587161450582c306cd32ee20b84048097012c032832699730cc40358326996f08bc3394cb5942a2b3420b87f909da2832659caef142132c645c84ed0b612b9621c866492eb34d46a78caf12e235dc4ba8d8b130e367c5ef8db313a62fa45728b86995f353c5a94505903a1412654c9f1104e266a652c5750eb21d42651c82d1b252c3664a88190e322c32650c4810c52284241cc2a1107620e45cb4c9b88c211f4185818b08b532664db89b5035d31862808c60992f283c31086af0d3d1b1661b86c51871323e37b8c90959b257450a4929924e2b344944c8d8e0a3872645cd551aae08cc5904c8593662e62576caed14b21b32350c6a10d3e017421d888899071d4c3ae8a24883331d420c44d589aa286263ec00506cd293e4f886d5149d31e66298400977727c42b48b9889ab2eec26a4c1f9432218460f4b11962224c20d4c1a50352191c303862518bd1976473865c98ef27c45d54c7583ce07845114c6d9aaa1c7c6ab4c4582a6078c3e04a87982e2a1c50f4b81996a090465943f797020fdc5308c2c87ef0fdc6224a61986e30e46128a611845318e6b6830f1ad531862bf8a4098bf250c57b4c558c221ec447fc8ff159a2402629cb7b1472284a628c26506cd312e21d83fe989305fc1d580ea988f28543fd8a890ffd30fe21d8431125d30f612a8227043e05f40cd4c3b8a9e092261ac35f06d60d8c511428d851a09c226fc7d709bd2bb61d38aec8b0b240c55e890682bf16142c4836080db057c0ad8a2280cf01b40398067014930ce08c8226986330444638a0d1882310c0b08c231055193650980af046e1476509864d0a3930be4ea888698571e941cd849a8ce705f43394c298eee15d42e84c278aea1d42610cdaf1b6220b46c988e88edb284c118876d043919f650686a50c1a19f260fc7af169930764fe86231255306e5098231015e087260cca0f0f02126260bc5330bb216da5aec9b313fa2d8c5d8860d16b930561d483ab0d7129ae40e8a6a9827321c0fc8c8894d726cc55b49658eee13ca4a5c9651296321c6448c7f18e629ac6384c0d936a2402605c8a7103a2282604c5b3053a16c21a6c18b044d0d161a68344869324041a48904980f004400b8473052230161bf8326956f267455b89a497cb27c410e49c786122dd24e0cd551aae203c50a49bd937a271a263c4c7138d12d626389c0893b127425a4495892a31125c0c3f7188d271e5c089c697072e0470244bd8c7636ac6e044bb89762bc425e8d3e92d712ec69d476b897634e231dc63b170513166e284c48d73) (ReplayFast.packedGroup 6 0x1acc61c463986fe18e236ecd351ac6352462b8d5f1b3e1b72615c7d503d630aa4b6ca130316306a0d4c1eb0dc606a23d1c1a7035a1e8a25dc96d0975108e21184ba92df25b44b745a3884625ba25bc5a3096d127e2d1849e92ef34bc4bb4c599a5e363262bcd2f1b15125624a8c5887ef0fdc62c44ab995a12aa621cc4318ad27664ec84871421329e6538a108237286408d8afe9713060c5c44bbb904e2eea622cc45142125964b28a1299a7256c6aa8d571022334c38f4cc999922862687cd5b1431184e3098a1299d736745064cab9b46286264dc95d1a3131860c18d0e87330e6464d4bf18cae3182527c58d149d2f2e47184068c1f07dc3074b5f834e2d7a54fc17d17e11bae0c286ea8767238c1d94a27953e28622c0c7d70b011b6e36d88e10c52289a246c0e1091929265248bca92eb25d450c470199d62f2a36ecdb31b0e2fa46cd8bbd1b5e1c022b1cd871b4236cc4778dc28a9b284436e854d0eea158a653cc73031a33ac6558ca70956372a65bc9b710792ede508854f176d2f462f389fd0a6607f245ec8bd17a12e1607f8cb68fe72e143f94e09849227f2703cd4d1ac538163b087550c65380e64888d4949329246754dfd8ad22c1a69cc1f31a711a0e00285ec893b1a0c24e4cc7942608bc6634df98902360a6fbca13045e062c1114a978f262a5c3ca4b0588c22c12571c9871b3e2f7c6d98be91c1637ec3828ae2910f1e144434d618df22322692c8d11a461be24f0c5010d2d1fa63f887e913c128de5c08d251029225e09a8a37112d29de1bf8a76986330c462b4d319ac234c26fac29919c929a63ba8a68949329246484df385362122149c48506fe0a4a5e6cbcd066137c63c985730b6d18d66ff87f11c1a194c70e85a30c6937be27f85d499931eac43c8cda8e033324380416b82d60d924b2c15f12c9295e0e58a5706cd37b61bf86389bd70ae41b34de9871a322a524c71918e5235e46b87f2826f292409b80e112010416082821c9bcf2e4c6088a0d174a17842614aaf97d22f642638b8313a62aba647cc8f1421184e3bb86129bcb2e0c70848d7961e235a6f1c7930c35098613085b09a87283c61281610cc11d8e29b85dd0ec6350a6f0cc11141a283c61281611ba10cd66808cb90669377e5e586f7192137766d38da90b2f0ce41a08a22849f284412785969bb732ac255487f868621fa5e6ccb9008a2f32620cc4118ad33962398ce488bb117422d4dd9974e2f6a149c29708e60a4c6724dd78bc630e26afcd5f1a6137564e7855b0f75374e22189fc9ba320ac37c4dcf80d201dc1954dcd86162c9a6e5c76b093a17f26e4c1bd036d370e5f48daf1b8529360d88a4d0365371e37c8c6683b3076406785ec9b8b2e942f084b89b872f6431d4b0f8df223424e0c6f30441202e6aa8d571382202c51248479b4e36a458a887e8c6b2c3c3f488470c692e2624083a290ff21fc5c44dc1889a06ba6dfcd9b1b7b357c6988d869b7306f40df83269b6f301c35c42f59aaa0bd46ab48cf919e34c26adc9b31ab536b657d83a49a4730dc61c8169070a1aca5e5cc6717950afe15f8a0e979731c45e58c7b1a451efe198832d051e1efa6d5c9b3134d3696653849c81eb0cc465c80f4970f0a441934b0397262e942f088d2955f384470f87f1155d26b66cf8bd9135a23f45f484c70c750106020813080bf017402f4271852209c21d1c3a316051fb63f687f2874b2c4c1d24ae393a62ef45718b869b471ec44d98afe9b3b1a94306867a9b330c0c36549759b12366c6be8c2089fb25d41ad44df89fa137a6cbc4b31a550e561b583949b2b0dac5114bcf979e236e46c88da9b231e945d14d8f85b20b543654cd58f5e242a588c9fd16210de61bc8cd497eb26e45fa4d858b7e133a04cc21b013208726b5cd6f14ea35aa6c1ca3f0f8136064e289a49807062c0be8c03142135ee06c88b28f9b219c1b38a8d0f9935e627385db04411e863da87a093ef18ac61f486788d6283c1b384ff10cd07564fb81d49aef093411482229aeb1e4c1104b4798462d1c507426184c216d26b9c1850dbe08741178a129ae3033c0484d6f917e22ac1aa4d6d848208bc3a74b4791062d1a137c26f06c135ae45f88ab06ad35a61258226953f14dc54f4145828a04c26b3ca1302fa2d824f0c653108e27826aecb1506ca32166d3833d1b512c1e40b8c84857f0afc3f58b2b160e1c225a3c6f9168a130a467cd411a6e35245a34887919e221a5d3cda71b522c545d387028be314b42f84d5b8f621c426acc8b3037606d26a9c7af1a1535463d78792983f307c26a4d4b86860d926a3c48709021e326a2c4ff06cd1ace35986bb06cd312606a8c489a8707f450a4d3f8a020d8269ecc8703f2322269dcc1f15ba135469cc7930f9e13fc54bca970ba934ce06a88b2991b0e141b34c6f88e60d4a5bac30f103a2dd2631c4730fb12de645c8b7898b72f542db8bdd89e204ba578c37d0c4e2bc435c422b942608ac12582229703369c19c8da896cb0b644964af1924e0a6413843f39afa0fca4f0c5a30c6a2c3a4bac3110fb124ce7058e0d1919206e499863485671e4c2e282b28dc30c2c59345fd98c617f44ba463b8bfa2782261c6e116ca2f72252cc630dc22d9431d43f398c62d943708b8109862bc41f984a5103636f2380c5fd0e012b9e63185fd15cd2d6e3708b6516b5)))) (q (q (ReplayFast.packedGroup 6 0x1fda55dcbd1121129f61ce8aac946f1c0c64b881493af283c508862b15f60ade38482b70e1d159650889cf141e18ac2b28b6715f60ade14482b6932b2c04459c33f1a311f466d48341146d1e5e645838518d91dee35c8b748ebf1d7c26a47638dbe267a3afc7ab1699015e11e8056856f24bc59582b706cd1aee1cf84008c3335246de46178ebe2df225bc943156d107620e80031a79119645c8cc2872b11941ca44a3896e128a2a6ca0f00061aec0ba44918f4a23ea19cc4810622116a15fc36316850ac642489fc847f15e412081fc8013002421c8a168013285421d8a0f001229f411f88e315ba28340a787790aea34e456e88b91366307a11fca0d047e002450a814f057e060c1fc83fd073a0ebc53e83ad11c6283c21d8481061626cc50b8dcd0c7215e415888b90f6237cc3078b4b0ec621cc3c985df1a160ce467d42b1941e22e42bc837f0ef21ec44d98df3141a2d3457f871107be0ac400184ff0bb613a411085d50482023c3c48d4b06590ac65b289fd121216144ab849105620e343cb892d00ba0a641718ce5179a3372248c3670fa221e467d848d0656186404784910de6272c30b85d08673255c31642bf94fa238c507843b141a2844315833913ae24a43dc814f0eea153451d849915f60afc2808bd28673284453e8a0f087628343c0814f142e0dfc50888e313661b7c4e78995134d053e1d783ad157500260a7823f142a1ec421d8a0d09020c2c4d98af1001208fc1858b27142d002645c88b3117226cc3d88aff11720c2c24089b3141e1ec421d8a27169a1c441ef818318c2169422f88dd1be6285c21a87d906fe15d463c8acd193624dc4fe800309d20efc3fa8221101209043b08755144a18b470287890ef6002419c884d0f7d31e6185857506fe120446e81831366100463c810b021e041c1ad808d0ef2158469d82410ec21d54193832b0f120a641a18ba910ea18b45d948b39426042c0cb8b290802116c46e8acd1936240407088b315fe27f2459cacd1426042c45c830b141e13a427f87f5142e09ac31c87d90d7222cc077856d04aa1a62702c411159a31d466c81b695e310c450b4abb94261ae4668473f85322144198414f847e053c1858b27142d1cc657f8b970d95053e5088a0f142a10ec5068e050c5626cc0a788dd139e24bc398877517561f9c36f89e713da2d9c2f3828914e213a457d873f1c511cc631589cf1426042c21d88b90f6210045668263195629c20a7c43b142a38145068a11141e26cc185862b117223744e782d315e21dd455d8bab0fce2d9c1448a7109d22bec51d8731029d2bc65088a0f0c56273c1698a1319a22bc435e83611c6308e411d8c189c5f07c469c4e058862285a0b5c33d02d505165068039028a2cfa6facdaf098908fe11f8439142d37ce4a889351211331e5098251198d37a64ba84c499bb009c09849e1941e1de44f04c2f9426042c3264bbb8712302a5dac96b1a992c4601f813095ef36c42624adf9bd231b227ec73909f928e6509810b12d9281e50787750cae140424c49ef94762bda41cc9ef119a30ba11fca15144e08fa182ca09140e0d8211fca1519ba38bc718843b142e10ac21a8305073a08fc4718583141e2b743bc88cb1a7227342a38b10847f0c2c24089b3142e0dfc4718183141e229c3d88a0d189a288457f83df089a29340f181e51c6a060c526858501c206bc120823f045e31d456f8339131a2ed46804305942e160c5078a0d061612042d2837f04e226cc6268a2113e2237418289f110a2213459b8c0b0fae2eea182cdf30ef232f441c8305119a100451c810b021e041c6fa8e0496cb27f45b285849c6b27f45d480030f7d352e0678d4a96cb27f43138b6485b30b641b34e338dee23546f388d09c6310c450b4e2f99ba370c5084e2d959a105c4848901057a2e5a003c007144938ae4fe8a09125d370e4d98dc29c531cc41104839959a326c49d883890cb2b343f248498a6621944244d9191be3642712cc0906cd31260838c489be7283c3bc87d50fae229c3d885330a5a28ec50483610c4e13dc6f984ff02160e944c6867495c731644bb8ae296cb180c5b283669c471c7c3fa4df79a6e36346954df3955a1004566890913fa13a43fa825f04d61a7266eca0f142a33745068a130216285445387b119a202c40598739136610045948acd04c623744848aff13f933765068a13113e225466e8a130216229c3d88cd11bee02c405982550f9e1ce44d98401159a23746a98909127627f43c985331be6186a304c361141218244804af98f9e27f24caca0f142218ac2288455139e2654494870905322be2710c0490e7126b662c8975135917fe30185fe9c2f283c3bc8a110fce18ac57d89cf0a8a0e92702c56109e638144c68930897f18ac595449f893e12fa70ac4d31a0138464fe8bb29c1f284c36a875915bd383650986c90eea1d3a6e4c52d0e21164e473859295832b744658ac11a72151c4fe46af8d5e1ac45124baf9172138c5d74be39b922f8a6efc2351055375e6b18c5682d70d0c19c816a9b9734ac6c64dc391ba31da6c5cc23141e30445068d5f1b1a201c17a8d8a9b47317463288c91bbd36766d08db29b1b20046988d4111b1362e69186611a11356e62e86611a12349c3f94a93914e336c54988449a5f0ae44814d1d990e32240ff8d1c9a33375c61b4cad986e) (q (ReplayFast.packedGroup 6 0xbf40608ab917d6364c52e8bb1126a24f449b893b0e0a26cc4f8814b142201bc05188e308722a7c4f18c97164e3374591895f13b2245c4808c7314221bdc3088c5d1292258c0708e0b1afa32746fd8e2713e236ec55c89ed13ce028c7288d2b04fe168c14083b5076601ec0bf8ba5046a25041fb8c6918fe32546ed876b03da17f46d28cff0786330c6078c2d0cbe19c43258c2485fb1d6c2ba85e71c6a28cc11088bf116a2a44334835d0c660c3c3b78a2d108109ae241838683db28446d38ba70e06205418e81e303da03f422187530ede1b0c3c7414b8eee030436f806f11c6297421c887713ce27b40a5857504d638fc57281191c8509ae3ad86df17621b6c5b885e705fa2dca0a5cc9716e1052650a830109da08820a0c37f164e11cc02d844681431b544dc8a9c80cf17b4033836480df10e467380c104d62594727806f0daa06141bf8439142a05040a48965018201bc36a8747030a09ac727837f0872278c050805900b60d6c13a85ed0cba052a050c747087234e444480a114ca33741ad840500520f541e885e882931d6c2ba8e47117213b41108a8719762ba402c814909da2b341ea83d10bea202c7254149880a05240a98d4b0bd92ba650a84ed117229741708e3b0e99202e34187928e9b28542fa8e228cbb0f541e886fc8bd317b437e414b880a052c0ecc14902a5050650a80c100de1b9c0c2826b12ca393c52e8bb113662f1446e895b127a147c0708141142a29744108b7302be139464b875b1c9105063c68d4713960764068837f0872278c0a088890142335a0ecc75b0aea22e44608e3482830dfc02c805b08e60d6c2f481d9188a028452a8db90282022c574406f8872339c03745fb9016357a037c96504d6030452e84390cba01bc54e89b113561d3408c8b7f153e17ec56684170f7628543ad88b909da272c33c860b19e61fd23a6c26b0eb61d32679c323167923b64e687ba8e8f05fc679406f94f209ac03788210e8d03361ad879119e501be060826b12ca23b43dd89d9061e205c32e8e4f06fe10e450a8e53023209445bf8e39192e2dd455483d507a2163c058820b042e1d6c61384ed150201bc2f480590199394e135875b0e991976060826b14ba26cc59c88dd1346208453c8bb1122a19743a34e4f90ee23b44758a7902be1d124b2c43919ce259225bc9b3096d1d1e3ad874692cb030450886df04d621dc47688eb14f22592613c75b184d39364ad860711ce147a135ca5d087227c46738b6d07fe102453f837f020604545668473164e21bc1ae858f117e1d6c2b08a1504aa13b42fa86790fea3024135871f06ce0b8417280050eee01640a480a1142217b43c8815297f31b7c5fc4e4b8dfa06c41ef8cb09c930c041104b7f8232102a3a3cb7f0e8d058e0b183649c8f09541288e42916f22dc72346878b1a232c72440cd8cf21a1c0664e498db2302a5e2c81717890c0650a84ed117226cc4ad8bad178e1fd418087929c8f279c4d8888a895f28543eb84ae9c8b33fc6d24e438eb615d42b04e419b9e0d9265dc103197538fe08686649c7b04345724e3b959a102266ec11d19b938e6566840495172a2c50a4aaf9b0e367c6cd8db31b5e2aba661c3c3169e3102066ccc3022a033271bce270fe138d651985e70a662f520c8c191010138a6142837289c3183449d8904884f285436c8a8485fb13841104031942a0d5c1b6836b0fea109c17e80309c0b09a43fa4067810e019a3a5c39d142a256c45388e3153e278c4d98739178e1cc41b4889d0faa1d2c48086bf0e211bc63a586f1114111e623c8a22958f2854563881f07361b642574dfd978e1cc26e9c935126e374a6fcc9c30c11066e0c2818303361d2a6c8cdf914212f266328bc91b490f0e4638c410786310a622c0231889352e06580e305c934ee14f86ee9a73032c07182e697cf078c5f34cc399862222673c10d07fd335e21c8b6d19ba0ffa2f4c5e90f82311607887be818303046228ce714ba0e7466b8bb099cf030462285830eb610e453c83ff081204342b08acd0b061d6c50e8d7919ce2d7266bc5830eb628746bc89fc988b03043ad8a5d188a0e7422a8575176235e44fe8a87117e0dfc1ae4c4594f203043ad843907fe043466b85750ac210245668d79188a339e3bb8c611421337608a835a988b0dfc5ae835d117e2a1a060c0c114290c5e18b8afe97cf037437e40c1992e37340608dc314212e661bf835e8183373464b8a5d030631844d9895b17722e6447180a308aa0ebc226851f14ca038430881af06fe278c1af8739018204745f34b9988722e6466b83fe973331844ad81831b9a229c64b8a5d08720ffc5b681151b862e64240837f13c60d6c65580a116ba33c468080030292052c0788c449733256c4d988a713e22e6437486e70db21fdc6c884e51bf9330e050835b023a033264bc81d061e2c9a54ec9a115a226723a6c747153a1d32648c23b05522dca63cc8dd10ed307e64884aa954f24c4553892c97f724ec15d87c4902335344b8863d1a6a35245738bd30bfa35546ab838d10221c0a5e9cd4d12e218f469a85fd1a922c546458ae6975f13a42ed85b28aff15fc5d745eb8bd6284230ccd9b1a6e18625b2c9fd12052d2e4f88bfa958b2b146734b439ac625da4d6cb93174a2c0c2f087199a121c646ad44978966125c69889ac95f72cf430d4af197da) (ReplayFast.packedGroup 6 0x256c16589fd12161fd4379860d100a0d9a0eec03100de15d408081dd087229ec20142938232100a037ca15095e1ba41bf847b020215d43ad8d79087232c427688b90a6608840378ad119760a4c08686511c721e940f687f50fee1bcc18382cd100a203c1b382e5052e15aa149c0310eb613b411088b90f62256c165867f0de60c8c3fa406f870612bc037803118ba15d423d8b931c9e284463981010e8e1bdc3ad8cb11af214cc3208b8b0bc225045d28111198633fc149878c89c31b6465e4293971625041fb8c6918fe32544a4894b095612ec1388ba507be1b9c2f08e51103a205c4198b731b76364c6d48d7d06d20a4c1ad8d411c16281464e82df1b4a30944b58d1f1a9a23444b88b531a12389c31e8c571bee261c55744af942a0e0c01881010aea11ec3ad8e4f142201bc1388747196214b459c88210ef6143a24bc52d196111ee018838308f6238c43b8a110202278c1cf8cdd14f610e4201447b870600c47278a1100de09c44f18cd6885314cc2dd43c397ce019a1cac7791495090e209824307290ed606f8b9a83373474179819a8727250c4ce438789b623b217fc2ff16410e0e08083830dbe3184508413d879a04f437e4383820200c471e8c270eee31845084349870611ec43442fd8f5e341217dc569133909c6184827085ef20746e142f58c7a261a165c95911790b1630388e1120108ce009801704650996189836684670ebc66b4101942a256c3d88101117213b43fa875b0aea30245368b5c83ff03941b241f58bda0bdc63a419b990e32240ff8d3d03ea0bdc17d4101942a256c08088a70f6212bc018823304ca040440e8a150f6200c42c6819b1b860eb41d78a6506fe10e450889e30e96337439c825500b600a46c8828f111108ce64b82328337062c0cd4265942a256c08088a70f6212bc018826500de0c2c1388101058a20742c6806f061609c421c8ce7142a256c45387b1095e00c43bb8a7919ae1bc43a4836f112a2334462875d0ea6282417e42c59422278c66b4265992e08ce3d887d316722ec446e8913185615a20a0c6070db1040650a895b1bf600c46dd8dcd164e394418789b31afa08cc4718bf50a3e2adc5088c73153e1bdc08083ab028104067058bc50e0a364c7138c9d18ba34ac50a8ba5046a25041fb800b18d2252c63f85a3192a376c3b58d410aea20440808e4484672c9c184830d19ad07b63ae88b6827729941aa411d8c1a24ec3e24115958e1cc2051cd5f1bee0bd41198d3d1a1100c621c813b0062028c05c830d19ba1994471875b0aea0522051c13b08722db41ff811508e500c650a813b058a0d244f88ab913da279c0188ae50742047423940318172238c1878e271b76394421c8dfb13662fac3828b2316e2256c3d880a31b2627145088c730a3e13846f98bad18ba0c344ec80e1127a245c37b8a9f129235f466e8e0b12c63274201803100f601f40f68ba5046a25041fb8c6918fe32546ed84bb04ca163c0808cff1b4a25ac2fe8d2a84cb26cc05186f718ba08d44a083f718d231fc64a894912c632746ed84bb1afa256c3d8837f1be6147c3828dfb1b76154466f836d1a5620f4150876b0aea334c5ae85fd0d8a13ac6d287f519fe350440483c304ca320c607865f0ac104064a083c31986303c616865f0ce20b2c612403181720c3466e837f0872299423983b300b600bc08083b509de10a401842c5827610e45b683ff022a11ca132c3f700163174634894b0b4625cc31e898717be1bdc3bb877918e6309463f8c2d192a31046ed8cff0ed636946a686dc83b31aa433d413b86922ae44f885e503b215d45c98b8b12820fdc0058e271b7617841628e3d15ca0e7c1cb811d0232040c64e8e43181e2e943bb83c316b631cc6358701129606342558da5097625ac721877718e628442f08b9316b6095416f8c25193a394450a8d2b150213b469a8c5d195e353c37b879111a225c4684897710022fac6c98497186e059c360813b04ca052a162c5750eb6238c0a442658d06054a0a4ca150f6205220ecc5e50aea1d6c55c89ed13ce01bc21c8ce7070e29e45b683ff0e9e040c50a8cb109da22e429985f50cf20884162826505da0d9c3d586150e9a1fd44018805144a26ac316839304aa1ddc50881e904e20b843c881d88bcb27c459344e5942a1ec44d98af1172e13944a18bc68a0b2afc50a434993e20d22221ca15196213b45e085330bea19e43fc8c50878b285445c8be114290e1e56684088693263c4c0837f06162c9c31c835d0b1e22fc3ad8d79150e0d241ce828112b628521a4c75b1af226044c78ab90872339c53c84090e9e2b343bb8a1118c20a02190c9c301450c062ba875b0bea052a17eca150f621fdc3ff866d0cde0c841a48a24850327f44838d530bc9052e3ad8d7481831b544f885048147256c62a406f80de0f1403788e314ba0bf403788e314ba03044d98bad0146052c40e87d3153a244c37386e905010bf63ad857502910a0650a88a712b612bc182414b8296284406080a300de325c54f89b311c629745d6878d142a389c6a0895b120231cc50886f7014231744a48963193a34ac2d189171c1636ec5e28d930e0a37ec7288d7d174a08d44a083f718d231fc64a8ddb0ed620446d28cff0786330c6078c2d0cbe19c461285751a29028e03783c513da279c4f8837f00de238c52e8bb11366))) (q (q (ReplayFast.packedGroup 6 0x190c38e46038c061612321c52d1431150e46e89b5140514f62ad856680df01bc38e8a14899325644d787da89270ffc53c8543187d122646e8bfe890f01f4665447f840608346ac4415935e32fa1fac60d07e90abe4448415016e01ec35c406f913a01bc1578a0f142619243ad851687472d1c3a942af942e01bc50980311431052e50b82e3147a0b92037ca19142e052c5078a79113a02cc058814b141e02bc29b85330b22238c4358739023201bc21c8a6b12be0abc5ae414b943211fc057852d11322274264853d0912285c05880b306a216440a583a3142a27643eb87d509b6269c2ad8b891421052e299852d1132227429e889511ba29e40a587d71429052e17e8b1f02962b343e884cb0eba2ddc4338001151a0d84313869c82970bf458f8281023a1f3c6bc84e702960954120856d04462dec5bb867b0002190a23fc0af0a5a226444e8965099214f444a8351069e164424388dd08fe124a243c89d1132132454e8489142e22541a8834f0b222ca450a87d70faa13b436c826f0fc22b6c1be89a514221ae44e68487180e0a440478d010b32186c66485d70f2514f60c2818b153913264d98a188913259405780b10166227444a835111320d3c2c888e3091221ac39c8c0308fe26cc50c44898b2222641a88895113a02bc1a788e3016602c443587391806124c50c447f8a02253c0b98ab7133a26945088487139a122423f82fd12fe2c7c140836713fa2a844ac89530c42191437981e90c36173c0478b6a891305cc0d2853d09921224376848b0b121baa3edc76911150e464028390892714b42998a6b13661e345e28a11090e272c4e2897f050227f44ad895912a62ec459e87a90c361f6c24584930fbd25fe00187cf1af209542cc808f1ae1259629b8a18929f176413b85d2924f21e4680490b942e040c21c83fe855f28440eb8d7884df0abc13748ed84821d6c44248bb873a2aa245bc86b1551075e1208d6680d701dc03581d681fb078c0ac80fc8f3318345b145898a0216243cc48b582062832451c6d5136a268a183c397060d1fee54487fa83ff13b43b485b282a3283c08c843904a205440aa805903fd00d60aa80350829225e4ad8a0d146a1f4243ec7590b6616d4274853113f921a60c286df0daa1e24508466d8cda30c2424ca0d0eb6192439541df83be2842420c9f1104e2fe45678b6890671b544da899e902326cc2f44763939e1d8a407ca1706fe111a405c60709e9200e08184028c2f28341c98779148a185a3fcc01700220c4424083268fe707bc0f8871f14291f4656684008f07042c1158a230e4e2a0a3bdcc410d5a30c23b7c10b0cb2284a3aecc5308011d4e6118a0f141a303c3568dd08e9b1e9c5d1474b8b16141c1b047498dce13423a3ca491b4512e625c8da489cb286450a88a71366256c6268cab09c91c4e6d88bd88df7302458f46f9946a2df2378c0450df50bce1798c748dbb0114171434196220d920b5c34102d51b6e04783b08d872b3409b46838186031445144058cb21012340c95d080919c65098a3b11850e4e507810308720e4a337c43b086210e44938627141d19b64a08a0f184a30b4661466998ca06346408b0c8cbf0174223465d8af20d4a328c8bb142919060708241008e19bc09744b9971625046168c4118ce12e452483228c772b3428f8a148beb28ec53445e993e220744ce45cd89da256c34045bd9bf62b8a15aca110eee0ad2216c8b91091104659e8c2882bb245c7054137941a057401f8136863b09dc14d8842827722ec39840b993e22ae44d985e91bf617d409d8d930172285a003c8750b2e21f400342bd8fa2369a119c103085a075620884028173283450781031b76389c608840f07ee002c0b08c25185a3104635894b08722bac64b8dcd164e0ffc2018e51017211cc69588e30822106c6be83ab00fa300403d899f1c1628440c689d90e0a27a44b78c9d174a08d46f08ca71b4e36a45c0831d0682075209dc5f50bd226cc5068a0f020627c455c89ed13ce285c5758beb08720ffc47187b1080625744848901057a205c119873908aa0eb422b8a6502761e0c6f988bb10e220f41c485bd09a60f7c3b788a9011e173470245f58aea26cc2f489ed13ce285c45c87b1141a283c081843907fe100c471895d12122f4453684e90fe917ae15d890285a30ea416845e9941a283c0818ae5142d09ee13d85ea8bcf31cc3f945e5912e28320b4c8e3073a267a066c86b0199059e4bf89791261058e61b8c3902d228343568a0f02ce058a2d7c6df163915ae506824101be04ba277c6df133512be4e68ca880af015c506449d941a08f44a7439382ba01640a84383939e15143894323971625046168c4110561be46d18c5d0cc2127469388d4860f105c51542cb89d619fa110ca1512b62bc2018c38300de00c40508221070601bc01880a10b1e2dd2110cc97150228520eec8b909da16ba080c9b3072501be50a838303ba1b9c018806f11c621dc508847b172631cc080875b0aea13b41108cb1174a35e429988b91ca2389c16586f718ba2e2c4a083f718d231fc64a8949129617840888cc319fe12ac25d83df072e207440b8b73106636ec6c98d7d06d236a44358d41140a327416f8da5184a25ac68f8d4d11a225c45a98d090c7a315c6fb89871b3e361c47e8d9b17d236bc2638bd90c750b2e3c6897b0f62) (ReplayFast.packedGroup 6 0x10bc2c78779142e0ffc54b87930a021edc29c88570cdd1ede50788dd139a10bc0b88a0f0ef238bc6558366885f1edc67d82d7085d282e4e08a16812f01741714095812a025c09a49e98ed625ac69688d50c16379c46848df8eb2237a33bc6771419270621883fe90932834424875b09da389230eca1712be086446e83ff086227022ffc61d0bfd27061ff8a79087626fe56e8a0e930329e41ff8a0f0c4230fa2a6c3610db215324bfc7ad06cd25ce50b8d41191625ca4beca171a82322c703495f92be1cf405980b10e722fac50c49658dce12ba4afc0b301621ce45e28a18920b2424551890491a7234c37b88d480d7283c0aa806b13e5216e5668a031429215e42d88570ba113ee0f184fa878f058419143c187820f1c0d74487890e1ae24acc0f30295254e276875b03da2702024c04910d511e623c839f07421ae2286c8b90a1923ae4db84611539237e29881fc9153284436f8bb688f311e450c488b872a283a33bc4ed0ced1f262da8a1488f302bc10c82170b1e082c20087d11652283450a875b1962285c3ed8a0f07be283450a847909da1d6c3e483d3035d20e66948cb1025d20a613a8a0a900b10ec2ce4803835e388422d40eb81b203aa3ffcc25141e2e4c2f08d1e8ffb167457a83fe8ff727f446e89028fdf10e420147e1903a2ce23efcb3914310a56242829489af11f426b47098eea2f5a144c70f05121c223edc11915c91f2607080df0a410b0616087f50c2a1f223dfc0af016a2a023ccca1503ba20741878b27142d077654087670a6e2a640ee46eb91ba346a32cca0d09da2cc22fbc9690bed0d2650784ff0d52133a0abc253086a0d220aaca0f02aa28f40ab465183061bf2320c6c1191a058a099c18b026517be4848bad159a200c50645bb959a10022a6c82907910406410810081af0d6c43580d68a770c3c5b88a188a2b28544538af089871e641b344ad82fa2f9a1a6c22f069911ee45c89bf12ae1d8444544798aea2a0222ac48519c90e8e0188a0c87030eac1ff4355942e0a3c0a580f31a020cbc508808f0eee1452190c37f0f7d0b6e50a87fb0ffd0a9e1c084ac850f11c423c427f89021efa122c29911d61baa11bcb8b074505e60be823116ad051e5ad84c314190516153829b0e1504ee67087c30ca20d7208bc6f71602284204ec4ed0eb616ea003c117013a0e743d889b3089a115c471800702761f5444e889f142e051404e80070276285c44f889d112a1f5408b83af075a29944d9845708aa238c2538c770ad228445cc883d07be051c0858103141e19643bf41478bde0d6c5758b3f141e017429d85a10b9d0516506832112b624045dc80e1035e09141188a1308f615a45d0413b88aa2c9c50b4117813a001c3eb8a1708aa2c9a04ec455103a2c9c50b4007800e0ebc1d68a65073a113422b845511c6027450684a706aa276c68783df1152045c437837f142d045e4d98bab011a284204ec7b113660c844ad8bc7120204ec04280e1035e08c41aa8a12800f0ebc1d68a6508ae11540038c97142d001e3ed83af075a0d6c1b489db14ca1ec400389db073a1ec44d98aff106a0ebc1d68a6508ae238c1438a0d028a05e4507804713b61ec457f8b77178602744ad8dfc813b28344ed87b1046e089c0a68e2d008e1ec40978bbf172a038404e89010b0a0c4c3f784031276002408b8aff04fe0d9c14181770a99051650983af075a0d6c1b48a6508aa283451a8b3f02f2283c0a28a170b1a2c9a0a2c9db073a1ec44d98aff11c620d45068e2d1426011c68783df075e0eb4532844d08ae11540a385570a5e1b541b0814513662d7c4898b9f10de269a0a2c903173e19044378cce800f08843fb8a0d12ba255c51a8039167e100c0a28457075e0eb45328a0d094e0e744ed8d0f07be1ec44d98aff106a0dac4718df3089a114422a81470aae14bc36a8361142e2d7c16d842b086a21bc58489a71396001a0a2c145141d1f6e1aa8a1316ee08c410e435586aa16343ed428792b613ac5ae417986b62bac50b4147941a29341f38131013e025c2c28147080627f400481170a9a09fc14381788fb70d541af89f117751df61b0850114b51dee36c8b27142d125624a8c3707ee103c6088c0f14be30e21b8ca190ca20dc2026ca1509e2013208ac1151431110e2218a0c832b06545f1447f94ce11fa180c30114191d7e50c88b90ebd1d3654587fc89732a2c3fe44b1896212e22fac5f51425028e0518a1683af1d6c0eb463b882e18ea2b5c75b0ad50f2646f874c827b0f2409e43958aea0e523aece4314251d4e3be883888cb119450c4749989a2862376c6550e9107b64b081ec8dd7069c6154359917e0d6234ec77b0cd919ee00e801902c5007e011801f02c516d62da824118b519165498a188c870b9401d88888b2328642c8806f141a227444c89b3142a1f5c3ea871d0a5a1b6408086e714262ca408587d10555164650c8a1500de28344858a0f0b22284c44e87d70faa15a4338852d0e3916761ff8a59081116460378a0d113a225444c8591142a191408583ff142a285c218843b0fae1f444858a0f16522254447871d0b3a285c3eb8895011e09dc13686d91412189c321854f1582284412a8779032e15b2321cc0709022764508892f0f022be22cec61b053a16742ed89fd0c861b6450486270c6e30fc1b3897d0c05191635c837d09c2)) (q (ReplayFast.packedGroup 6 0x285416d895712a2016219bc61b0b9e023c346868b06aa2764500828914e10ae650b837f0bee1de43a887610eaa0ae402e888919e210ec2b28a01066e177c3c980590d6211ba19bc61b011e0cda15cc5cf0f2a177c31082b900b1172e31082b88b7b188450b888905ba11bc35886f286ab0dfc19bc32714320c2c59c42b992ce1ac4351409185920b3c47287790f9e0a6439e873b0e5e1b7c50880910dbe1de43c38a3100ba203a048c7b5142e0dfc15c805d1462173c1aa8643143226cc6a38b4d06520cf404842b9942e0dfc3e7888919e20cdc15c866303fa28521aac439066d0ae621d89fd05720d9a19bc43b0bb21e4c4fe82b988de2c4c15c897b12050a8e3108a7080eb01d401a84790b1e285c50886df06fe1ddc5078299087233c402e82a3159a0a4a151ca11139e2374151879505aa342c4d98a1885472844311870f17f628620aac6c50c8101d650b8075141e00c450c4075806a01d45078a170a7212041088219141a055414c837f0616340465c815b942e283c1c9895906c9054639c8a7880eb285c10c8075022730544e04075842208645078a0d142e055446e8035053214e403a86d5136a182437588a302b20c3c4908a17141e0dfc0a58cb906aa2f340a840759c1639441088219141e283450b81551a82309424a81611822103c6168c4118d62e9411a8de118ce2064005894b08f21c1429c8d931bf6368c25584bb00ea1cd44f88e271b76285469580af01721dac5c98d7f0bc20f1c5e940758422285c29c8a0f087209ac50683930432055401a829904160a8c1bf85cb0526052c11980f3022601d420d8c7506ca056c19b42a3941e28345d282110432285c0aa83931aba389c0578b930bc20f1c6a08c25092a283c50681611822103c6168c4118d608d46f08c671032368c255896b1a9a2d4c005894b097625c46dd8e5108f214e46c98a190b7a31e415188ce8c1310e423c858f0e6a2854057829302e22b3454789a28b970dfc1a88d00854731cc092cc5d0dee1fb204acd79143a0d9a01ac0af0cde00d41d783ad0d7100d62c78211042e19bc01a8d41142e2e9411a894107ee002c5c985e102221a74635894b0ef21f3c713870511c6394404a8125147a1c1c5088c73031a0a8c2c784790cde238c01a87790f9e02540928707142228f41088217142e086410589d9090e023c30d85d90f2627f449680ef0bfa054a151c931125224e44fe80ef0b961a4c3c983850546054c11b861b19121c0450584ab0976078c64589730c1220cc4108a188c13317446888d512d635344be860913e21f4c50c460992ee382c6a085391b2611e46fd8dbb15ce352469a8d2a8bfb00142f68a1913660c4c6a980e1159a0bf45be41258cde00d421d89670bfa00d4552843b012a163c10882170cde285c3bc87cf11c60864495893b127227f43ca8b3500ba2844135837f08060b844448125016e0a3c35c807b02a628540b88849083607d22fec9cf13b2285c2c7821908062b34243808f0c361bcc3b089e7117a2862243c5390422121a157c76113ce230204acc150cdd00d65d2823512820fdc005866d18d6252c6128a0f1c4e19bc47185391b2611e410c82170422082c05980b1015e305439c8b930ffe39442f08c67103217f43048a0d182205846e28747095612ec3888a1118e6234c4b58a171a8200d41bf843902aa35346ae82af052625c45a9805d142a2b340b884410f3207c40fb86f70a8631743f688cf0b7a36ec59b88651431020e04a808302a51e662c787950f261cb45c78baf129e0d9a388c58f0eee2cd44e785fd0cde305450788e308f2086410b82110416285c1bf8439055e0a4c02e8a15159a2a5422085db183a1e4a304ca0f142e00c450c45fd941e17f421c8a168bfb0f7c5d2823512820fdc3368c6b015e1ffc63388190bc202cc33780b10e72394460a8e0b1726002c4a58a0f1c4e238c29c8d9308f2163c50a8d2b12de28646be871d13661ec445c8dbb0e222ad42fe88211b461c043cc87590afe31cc05c8dd48bfb12ac3b585fd1352208c4108a15136602bc507857f14fe0a4c53d8acd0f6218224d4c9a9078d17f66958a150f621c146fd85fd0e0624ec2f749a98eb605221e3cc25141e283460883c690cb27c44d9881d0f62219417d49a39436150a378c6df134501663168a251352269a01aca0f142e10e410c8211006a283c50b84390032007402c81510de20b82383cb3513fa2a9a243cc07090d172e3158a110e36172c4fe870713b22eca505c6270f9e1c1c4ec8bb3127227f43ca85411a7d257e2a0861a8cdf285c10c83ff086208642008acd07fe282c46e895f141e085c108858f0ef21f3c52288dd0a72163c1be86e70caa17fc313866f0d7217cc4ec8c07127228aa522ca49140e195c2c4850114222784383871b1489292623c895f141e163c3bc87cf142a05c45194a4593b2384251ec93b0c4217ca220c8dd0f5a110468580e1193128ce46e8a1913661ec46a98b7315aa33020a1c53906fe02bc05984790d7211cc138829106ba34040a180f101f228b613e8e2906e128ae0478de294170864625495f94f2285a0acc9d90902268a0aac0e502b2055242bc15303ca284240fc81f0be11ede2a185d911bd14e629c895f14f2285a1dcc7d70771187629686d88a73285430e895f043214e44af8219141514e650788dd139a) (ReplayFast.packedGroup 6 0x389c0b88b93171625041fb800b0bc22e94088869d18d6252c0c68c731bce1c0425584bb1b76382c6fd8d9318ba38cc4f483a7007a24ec3cb87051a8235346b1897715ce352469a8d2a80f32a3c3db887d157a01e201ec0b70416085c23c8539006a0e244718061015e014c10c821107f2020c0b880b101661ce42158435141a28442c7817709e216cc2db87350e5e0f7c01e813501c216144d98a18807b00f409381b7193206bc2f68a9d02b20a3c187833506ba04fc63a417791c604bc07085851366286203cc9b50eb2240c2d980e117b9014e21d895b09da10e450781710ef21924305855308d61e4c1ef8440809f02dc50880610876238c23c8219042e082c1088001087210ac1fc8a0f142a02bc35c807b00f205c43bc8153009e1924305846b0bfa1e4a027c0af042e08440a980b3142a283c10c820b0b1e020c5be812f026a013c278809f00a605dc0ba8857026a28342f18c171431077e47189d908a218fa05bc0b7015e02cc0588447139e082c10c821102e6018421d88e3006a0e242c7843907f21ce4507853b0c560d7449488bf03be082c10c821102e60b3c5b88a1883bf077c2a485251431077e4e78a0f097e18ac497893b0f26281c3bb8a3b18be36b40708383053e1f2205bc2f7143101fe3aa87611449018650a821900c22574201406180fe018414780b711c611e410b80350422163c50c89b31aa6147c3d880e1121237cc35c80af093211ec39787550eb6283403d88e3075e31e43dd8a1102a60d1413585ed03c2079c1c787270c2d04ee2718df080ff238c10c8cf5015e279c01a834b0e6a11e42c78a1502e22ebc2438a1880e7354c50c406180c204ec22888e3143231e42494061827611444ec88e3006a0e2429c8a11148611a4198813b1422290c23a845113b2238c18d80730046006c0598a1108f200d41c482170416084450c8493114617b40ef84fb00fe0d7444481b500be04fc030846680e704ec18d8331015e238c01a8389043211e42c780730e6a0d2c4f3835d19ea22fc50c848d142901ce09d89d911c6114423c88a306360cc40578a1108ea00d41c4821704160d7432182e501f203cc1b28073027e119c236837706e111a6197830f164a18fa030c46900c1124e23c89b3015e08642c7873519ea354c24c8a14866304ec22889d913e21f4c50c413b892612bc397813b061e0c2c3ef413b895e1cb401a83890a72163c1938cb90662023c50c89b31432190c44482e500ba03cc2ea83650bb6167c1c6887f1aa204ea257ca19095e086467a44af88f226cc05788e30b1e354c50a849991721ec450f8baf15aa0d9a249c03511c611e410c858f0e6a0d2c4f380af08062b3450c8a1502e212365d7848793661ec455d4447982a086421883fe874f25c46a08d4c86230d6c1888b86871710e41ff4355971620aa0d1c7ad127224120d0cc8f1b4903c60d081a3025d032e06580f106610cde6168c40863f14a424c8d1285d3238c1d38bb285ab10ec3fe42cd91ba12ba15cc3df0e390a8e3c9863083fb092c1298a2282e7061436f8222812305f4118888480ef210c50a407598fe3252034c06900ee0cb2015c02b111101665fb802b088d00d610c8035182a270450b403580b201d43bc80af006a0a6429c84790432163c2fb809103fa2b3415182d505d2285c201843b08720b3415c8075012207f410c8acd080610ec16680b30162100439c81730dd228645b98b22857328ec1b085010d360c7c15c84150b9d0ae646e84bf03f60b341b08589091615541c582011a0a240c50c848d0afe2852151cacd0ef21f3c15185d90f261884538843b08050a8e3bc87cf0c36173c02e8501142e0dfc444843b059a0d8415c854105450b3646e86ed0c4e23c449741fd812211e446e8059015e01d42c787790f9e02c40598035053214e410c821703fa140450b856906fe0b341748919127627f43c982b90512186c4f78361011e23d41be86b908e636dc3fc815909ba1cd41ae8a19117e287a166c03500ea082c2c78211042e086423c8539016602c402c809103fa017450b837f0a0223743bc87cf05ba03bc31586270c42054c50883610bfa0ae61b3879312bd07f62fb88dd0ef21f3c14c85cf0e3627f40fe843b12ce285c20a837f1212241c16a80e106ce0e344fe855d011e237420183ff10b61ce431f82e50c860c3c197879b142a326c50c41fd8f9e1c6c4fe88dd14e218843ca82d5121226cc50c4091942e273c5088035122624844ec807508f2237402c858f05320864105837f03fa01742808cf10122023c045861b143217642b488dd0ef226cc2b88a3b06c227bc350880b0bfe038450687930bc6354c5668134812311e410c848714321f444d9809083fb273c01a891d122624844ec847911ba01d42c787790f9e086438d8a31090e28643e88a7913661f146a98deb0d3102465f6890880b300d450b87b50b1e084410b84790a7201d405980b1015e000435c809105920b3c16688e5034e06b414c821900b230544e04059942e0dfc2fb877900b21d0439a89e70572198c2ec81fd14290ae650b87cf13fa0d9c31082b9142e16f402e85cb0de610544cf873913010ae62e7805d11120b7423789791a5d016650b837f0bee1de43e782b9066e17642ef85dd0f2627f41c680590ace273c39c849280b328445008355011628c402e82e305fe))))) (q (q (q (ReplayFast.packedGroup 6 0x284a0afc15f0ef908ee47083348473041c16140918122284a108c50d142903ae0bf80ea833b0c2c29d4101835a04020cbc05d04aa173a0adc8230689055e12a808f0ba9052650c858b073612441b041298faa20941e440fb91ba1d8a05bc94b016d03060608a18816f02dc21140e3846a2502039ca1118e61bdc03a4063806222d202fcc49052901060208b7300be05244cb899913262074564830f142e0da42ba863908ce00d42ac8a0f02060cc421c83f9142a100c1ff8cf50afe18ec22684511aa6126407082411005010602f85750292265c4cc8993103a01045088777142e18e401a821100c601ca020c05f00821ddc0a489971332264c40e88231042285c31c8035042217d4039c2a9141e18ec08187ee8083017c2ba8149132e26644c9881d102e0c3c50b8639006a018c6308183142e283c0208103087227d450a8cf50552147a031c6550efd010651f8481142e0dfc02081030b821f0413f828f02b5017e187881d0292284c039837d00be018c50b837f0c72119c26c88bb08720d7405880b30d72106c27e829105ca03ec0718a2c80c70df450983ad0d72334202fc1491426042c039837d103a265c4cc8817061e285c1bf8639016202cc35c835d0e7213f41488063142e0dfc23e880f08620c1c065827d0c86017a031cc4b00c60dfc509819702ae340419c80f9025204fc3c14063833a1004154863a80bf0a0c031805e833b283c50887810ac901ce50b81491426042c5b98369103a265c564830f06fe18e4233835d016a02c445f873908022b3420b8a1500e6126427187b104822bc460b8909047608e40ce82c1044629e412a84ce874b189c3148cb3141d09d6238845c83f319842344149903a28341878a170c720dfc233865d06ba22fc1e28993104620844cc850f016602c45438a1509da285c4cb8ac9029228540ee8a870f6231845088461061e264c41188211332143c0c584d7016602c439c8a1509da285c4c58997074a3184508818b19c6118405980b1142e28541bf837d19421ae427e829104ea05445078adb0f0213d42468b670d42038432181f90cce392a1d2cb73047608e40a88c19141e132c3c087f50692187c1d24149829239343d8895b09921d945b98ad5175a1fd411d81510c2a283c1b3834910121e1431943a585ae0d9a12eca0f09ee189c34f825d07491236507862b087610c46d644878c4e14fa1d1caa9074511b60c78b9c88d31c642f3446786162c9a06bca3501ad116650c89b30f522bfa229c021003208c42f6808702fa20da223c7b11429101e20b8103080d11164da88dd0a860d9c55e860e888314043bc8ad2851b0e5c13a828c871f13b4604438b95aa1cc216acd311a8223620cfc655194906760c2838f033a067c16a8a0f0a96060c1d842d588ae29e450989fb033a0e2c52c8a0d08721ff42bd875b0ac2060c3bb8a10833f116422b837f0cba0b545078b6d033d0b560c186bc833f0dbc2298185031e0c440478525143106761c7845705aa29e4507819714221e040ce819f08a606141bf8ded0c5602cc28486db06210b5616a8a0f07f3284c22b84390b3a28340188a1885ab284c1c782d50b1e18e216ac18507f20b544e7818314210b5622b82d5030628421fcc4db131e156216aca13030a1dd416a818314261d3c3ad8a0d0b3a2bb421d843913ad0b563fe8a3b05aa10c431582d2871f0e3c0c18a10871f28543eb87d5113a227c0c5818314260e3c0c5889d113e115c485874514190e3e50787090d7a28ea1bbca1305be0d2e0188a0e868b1b942f843359276180a198c10315c90c6e4d98df2859f00d45cc42c3875e34ca159c23d0f110a7e4358aac846f03045688b4a84331b9c3bc8c268423163c01a84f2841700c444541e98e4207a450841db9b4e21d46d441d5874e34ac3b54177885607520b9ca1706fe1112099c1331425020657e808082b313fc28c41539a1e28520a1c7d717e104d650985690ce1049e50b8291111104165078c230d5a0cda05bc6691bb5020e5ca812f175233da03dc6fb0cf101e6117810480d328540f784e905821fd412f869880c30b0c15d897f121100f62b48394806b02bc034820b042e11e401e80610ef208642008acd189600d43248a1508d605c4276860b0aa61e4c1ef8440806b00f450a8171088e018410c8c4b00d21de4057820b0422163c46e80790b1e11e4057803d142a08642008acd02e2018401a87330cae19545d78a32806b283423c88dd006a00f450a817100c208646258401159a01a410b8a1913661ec456a807b0ef20df469980ef13c21a5c27f8a3280f7050c2c888911a2e1c7203cca111c2e18ac4e781730e662ebc15b4069807a29e2030c03d14f2283a029ca8f0f6d013e11b88d080832844045806903b500f650a803d00c2238c21c8035141e013c05880b3112a1ce45f885691022286201ec03d006a0184020804f0872283c51d873b0b8615c450c404180c210e45078779006a02bc29c83f90416085c23c844700a602cc05b843b0432084403c8a0f0ef2020c5068a1111c60e240f9800503f624e42fe815301de01ec34b869f14e217cc239805d13b20a6465c87c105c6178c0204079856600f6057806102e20fe4105821708f2238c02982190b1e01e405b8a110dee02c405987391ca2082c10b84790a72111c03080af00a6086410883f90106) (q (ReplayFast.packedGroup 6 0x2fc1bf839f07421ae40bc83530aee28641208cb11429036650c84cd01b226c431640378bbe17741288a0f04aa22fc50c81b116f62ddc107886706de13343e580d91362272c4bc8037145e24b42e283a509c228520d8ca0f17ca14741ca80eb037105e605f88bf07be0e7c1d086b9148e089429384ed14290376215866481830e7c1d086b90a3a0e74471806f0182114c20189e3085621ac25f8a2318ea15c406e8a53077611d4247833b06c904f605f839f07421ae445f83df11da149c2768a1481d713344bd80d999f60bbc42240bb8c421bcc497862f128a2cf2048c9c5139613b42bb82a3178217742ef86f30b7e00dc4aa839080e310e45bf406f9a5601c423c8c9f082e303c2078335174a08d41a2894b0b4602bc5c985e1058620646ed8467141a28542768171016202d40598413081a2b3453d8a191afa1efc543863d18ba1bdc0be8c61028e39446668d3508d201bc04881e503c2036456f8241040e375c293852d017629ec1eb827081771ae4066837d01d635ec5078c2303860714356809903f212846398dbb1b1a37742598e271b0e262405d40d982fa01c40588479082610341bf822307f62ddc135829103ea0b92048c417141a01c450a8a190f7e05f405a8a7b01b209c41ea83d10ace024206cca7b159a10342098417141a01c450a8a190f7e01bc23c817d016a02c435c8b7701b2088c12083d31c9502ee4778c210ac636846da84c51379026650a84ed0b1605e2037ca1514321efc0be817104060264106825302fa285427680b306fe06ec0de81bf18ea35ec23986b9052209c41998a5d01f21fdc037835c8133024413886b901b20f4c23f409187aa0f440da408d82fa08c404880bb106e21bc050407194f60dfc0388353148e286404682510746087a046c17d06fe01c41a98a47141e1b1c6be8a19061e0d5c45f86391b76105c5068413081a2b3404b8225027a0f7c29b808d1726059c64f821b0132094c6ee85f91a56317420b8a0d141e1ab46078c2306aa103c0828c650a4a34d42f08ba51ab6200437b83f70cd2358460f8469142a363423e8d871b4236cc19a894b12de119c31e898917d2131c566822509da14840708e510826389c5d28d5b0dee31742b184b318e607040d884631a822f3a0dcca0f0ef219244334167943214cc5068a1509da283c2ba8649175e11ac180867905da1eac30286150d562d343fa895316de0b5c0b38983072904f61bf807106a6291c20b8a0d044a28542768357117e0234293409784aa1de410d408d80e20de41bf8353148e283c3638a19061a0c3c1ab89c7082e283450a8413081a306c4ff82310ef21924125825303fa31d423a8463011a26e404b83df0a6a06e443383cd0f5605bc5a64097917e343a046c46308ea10342098c75046212b425f813d01b2123c1ad833b0ae2019a038ca1500e2229c50c40719432105c5068a15012e13b40468225065a29ec0be8211141e285420b8a0d011a1b1c2c580970aee2a1c2768acd00e227c444e8179043632d4323828c80e3105c50680970aee2a1c50a84ed02fa2b34507858b09b601c404686c7044a14841548577141a285432482190db2110a154c21b04aa05e415486270c6e219a196c52d0a4d0a3612a886684230e8c5774179942a1b641088360812f05f420b8a0d142a2b341bf8a9f046228645078b750b1602343638c1b187a2f942c68a4f0c9207b4229846b012e283c32486e9184d025e0bc86d906c2302c12287a5118a23343988c47136e26ac25685bf05fe025c34d4179941e19240f586270dda1b9c34f86670b71039e240830b0659023653d8417141a28541bf83fb148e0a0c1a988bf011a28541bf8a4706a628141ef871c811b2ddc1488271105228643218a5d07aa0f445ba856b02fa17b411886fd198a06e2038c5f9148e10c414b848514f60dfc32182e500e20dfc1a9848508620a5c20b8a0d142a29ec1468271143229741e583d507a22dd41f4856b01ce0d94045817914ee1912038cb77011a2814199807101e60fac1b280e707d115c609180288ad715dc0be8a1903ba17b40da85678482392a2aeca0516ed15666e38b450585102e1ce840a8a9328344ad86768a831954312453f8eb6283420b856a89e313c450a42c1858231046218a6106a914ee1b389fd19a914e66848163161d14966b08ccd0846132e37b84ca8a232e942f088828a1f31045a782348a1b231445288a08a132c3c5a7830689fb03fc66343dd921a245434f43db87b60f740d744fb936601045d544f78eb61b4a27aca0f0cae2782279c035044d0bce6ed81d483eb0bcc0fa44e390ba2c7a26cc3450319135e3b38658899731c458743e38fa20f8c67a44c99426163428844bf944631d435b44af942231cc37b8c7b183d12ae118817d0eae1cbc47583c2892b2de450c4235846a31046218a611bbd124e0718c2d188604146088dde892328643d889c3158a289a05bc949016d04460718110891b359462b447d9aca3162238cd6512ed0e9e4b583a688d325ac6a744678ed60e9a22ecc930955108e6498da487f3125463443f7892a31aa005c49500150f261fb8c68868b0fdc635433587ee002a0a3c14711910c1e0a388d08587051c63342c19716231a14acb8b128108d611a88c68507291c5cc40958b1a025213fc9f10d0d067e368819e8433193c10c407980f2) (ReplayFast.packedGroup 6 0x291c09086b90522286450a87bf016a22e4543827114ba084c1038b7b06fe10ec01b88171a020f6c1ef8ab50f8e21e43e640379432285445c87bf04e20f6c1ef8d0e8067048c523806f005e01c45bd8045006628641bf8b751ad60d4c03c843b006e26e43d987670a6e13341388b770326281402682550aee287c433404d8356221201bc07908560154026837f148e0d4c1418a19008a35ac5ba817d00de00bc0388a0f16f600cc0b28885142a095427683b9081215dc1a4843b08622a1c2358867006e0a4404683df0a5a20dc6dc89cd09b6097405f408d94321eac55989270f8d00de50c8577150e05f45bb836f140a136c1ef803717a901e6037802f081101562418253086a0a9a026ca19008a35ac019806f005e01e41bf8a47050628640228d6b02fa01bc017807116f600cc000829104e2297450a84ed081210ec218808d07be14cc296809106fe291c1a98a191ad62dd40858a0f16f60904114805509da283c1bf85971a0227344308863163e19e44aa89610aee18bc0264055969a26c402a4091910a20dc0de81bf18ea03e4199408d82fa28643e3808d04aa092c235859706923852046c8ed0a4d01e65bb8a0507be01e41208a1509da149a03ccb77140a0f7c1b7837f148e0d4c1418a191ad605f40388b7b110a15dc5ea8a870812177c12a8a191ad62dd40be8a0f087610c44338037099a2b4426d89b1135618bc2808d8480ab13b42c5836109b6175c313809116560a8a026cb3d17810116019802f00de0dfc0578045117e0dac1b18409080210d42158a47046205f44f18c7516ee09c452e807906fe02bc017806f0802291c1a98a151432325c0388a0f1372013402a4079906e0f7c3e38a7318ea30d423a8463097e0f3c0b740558a0e28644dc81490e960f7c000855c809b0dbc2978b7704f209c2022c06f005e02bc1418400806701bc017803500660a0c200403380de00bc2008033142a0d8c1b5806f005e01c450786490ef20d2445f8a19006a2dd41bf8a470412083c10a835310de293c2c5840918c2278c21d843508562ddc2358c7500020a441388829106e023418f856914ba0f7c02e84770f8e0b8c25584d3008a34041338596806701bc0178071141e1de401a864906fe1d6c0198a4706a621bc23b82190dd20134000836102862852026cb77140a0f7c2858a14806701bc200802f873e0e8435c8095140a28645bb80bb01b2283c01986c7117e2dd41ce804d02fa015450c839f07421ae404a8a0516ee21ac05d80d9073a2dd42b88a0f0d8e00cc3bc8649009a05f40028d110bda09041028231045e0c7c02e802f142a22fc278852714320364507877916ea256c0b34055837201541b5836313fe08c4129883701ba31d202ac575150d013650c89b901421d0c50787790c9211ac45f8a190a6e13343c9809d142900ce50c839f07421ae404a8a0516ee21ac05d80d9027a2e94507851d193e0e5c1ce8e5116ea22fc363825514ce01bc125825311c601340198a15143215c40f98847100e308c24980e3068a283c3568b770a3a03145c985e11106371c40c800b1296327c6ed84bb11c635f404b81dd1b76317403c8525181e0e9c6ad863d1a6e11a46eb8989143207cc4238d7d1a5636346c38da11b662fa42638d4111b6389c2b1404d9846124c0718345141e1ab40628b930bc2220c6e388190016252c6ed84bb02ca09042b88d7d143207c4596884700ba389c0178d4103aa34ac09584f119d218f46078527096214dc69a8d5b1a92233c2468d87131236846d98a15012e36ec0268be900aa131c1ba856306e22a6c46d4033941e147406282410d8e35f450c80330f26308c24980e3068a283c356851d018a2e4c2f088831b8e2064005894b193e376c25d816504821aa427f80eb09ce146434c853705461fcc3158c5d1c4e100c6dd8d5518e61bdc03c852508562c3c6848c0f074e377469b863d08d210946eb8d5f1312361c6d08db317d2131c2b18d9680670d9c0198a8709e200bc02e86f508b215ca09ec39f07421ae404a8a0516ee087a075c241018a139c29340d984a200c410f40bb8fb60e7c1d086b914322dd404a8a0516ee21ac2b88551141e1b1c50a88e3072e02ec04b40c1851e0b8a05dca0f044a030450c80050f56119405d40c181821924118851c818313b42bb8a19114e030412a89fe818311ac4338793085102ee0be82311a21025e50c88a7141e0da4112857702fa32c45e08a871af2025c29680c1141e191c56d86d90f420d9c59685c5197a279404c8955017503062358867017e097404889b113ca258446040bf8db21e841b0409594320e7c1d086b9017e154445583df012a0904118852709da285204aca19073e0e8435c80bf050615440be851d17ca082c1cf83a10d7202fc1418673141e1b1c61e851d0c9211ac2a8858d02fa28644718b9908e60da41ef8b75072e1cbc37486e70ad203ac04a81b9048604f41cf83a10d721544141822704a6092c5cc847314320dfc0128a15018209143d286d901b20b8a09ec02f00ba133c3b9871b0d56233450a8a1903da217437740d985f22a2a05fc17d07be22fc05f837f073e0e8435c817906a615dc5ea8a19150e04f41288b75072e238c0d883df17aa177c2ee8a19150e283c4b38969154a1b1c5bd80d90f262c7c4368a1519621da43798a25128a0b720d8c03707be))) (q (q (ReplayFast.packedGroup 6 0x11f41dd448f9afa0cb2205cc5d1ac2102a246ca110dbe283c50887750ac9120e1e482d488ff22e429985d90b6911f66a480a288f722743ea87d70a7911e65078a110f0218ac29484ff056d11de6f4833a804f009c29f4325941e0b7c0c58781069218ac50c881706fe31846718a6f064a261435086a5080d11665c9845888e334d4027446b8afa125a027cd411a92013a1cccd931b0e09ac1cc4465872e10c42ce445398ba372c6af80230402114a22ec9ab1b01116662e88db004608a469e845882f3375c0bc8023045234f4666441f9726107a05dcc23141e30441aa80ba87df2e4c5d283ee809f31745c980a30bc2013a22cc5e1096508664c38d7d04320dba229cd23032511165c9851083d3317458a8c8503d214e21e6cc5d009a31946118a0f141a30441aa83cc888730445068c7107722842219c055169107a60f48c13174d02ee5878b45017510a601182011a49109637b8c5d1c062e9405d441f974a1784027440b983e132c22e43e993ce11ea080c10104710f6e5f48d931a0e0c321dcc3db07d10e666cd83b8861b38041868267098e0e64382831e8733251c1cc87e91bf6102a209c1210701102e6ff88f70e0a3872203c4d30ebd0dd624f830d06e90fa661183e9141d02ee5c980ba87f723742d743ef8bc212ca1f5cdfb06dd0fa64d688b31a110f6e08b8d08866b38041868705063e0cd21eacbdb1bca1c141c84383863e0e0a0b3c3cd02ce083c5a281468733380418683ef0fe21fa43298933093e0e6415443d1942608bc20f416782ce0f366388c7b142233344ca8524809b0a54026433397d2131c18f8de50596387c199849e831b0fdc0c643cb8552127a1ddcd3504ce09ac1b743b99bea12d419d41f799d2364c0bc8d3504ce35245ef83911a1a2fa457981f704d5098e4578262874b232c61d43a38ee21e3a19bc33705810e0e1658382874326246ce836e866f2d3c19b43959b36091c6de4111846a2d3c088439193be0cd21c1c4a306eb387c199436f97be2fa419dc9d31a1a0cd61658e1f093e0cce3f882a8865b13046d884a4865336bc25e431f97062772186cb831c250c065de89dc85f336846da42ef9b3e2642171cd9f1b690b5e19a896285ab0cd44a5400b8016252a167c94912950b2e728890e8587394449f42a99ca2206a13ccd8b142d08e613c8a12846f120c11b4097812e28620cfc779033d04160828a12834f13f45094147854e051a0c7c18f047104060d38100854f0b04161411182223102151c63d13110a3650c881d144d096601a8638846f096415341f7962a07da029ca1900a600c450b4053942e285411b8053164e0c3c513427b8e2a0e0a068c3af01a109e651d877e846f2854506805314321b5411b80071215072602d81c8838b121450b880f052e0dfc02d8ce480a728540e2857500a6285a0e2ca1504f209ec50b87591c7a071213dc10315ca285a13cca0d02062b9450b42098bb61462029c759041210e40b8805282c71b04362816284d7364c47e802f1b3d099e6c989911b3e097e6be8036805f00bc23e425d8f7a076c35786b484a3369c6d48229048e21fa0f4cc8903d2321a011c023004201ba123c1ef03e201e2100c1fb040201e2114c019003601ba112c81d1539087e2198397080d068e1ff8cf50cca238c0d1416398fa058a046c08d17b1086e12f82470fe9086601b8af2817f0e6c05f421194221b2438b827b11bd083e6b081668417286c67a8a02841302d408181c4840f0b546c34205985a143a101cd5f08f907f63d88df883ef01bc6af41f5976a05e201bcd35006d014e67a8052806f11a401b41e189b621da0e2ca0d0c221522060c38900ba03020e1c1f103ee080422241bf993e00d464e41bd941a0d6c51a849c827f04fc1ae41bb91ba13ec63c41b19846283c02288830ab106ae022809083331eec02089a68123308c5078ba51726178444180908327284463986f711ad05e65a8848c82df1bdc5e441678dee33320b2cc5d0a4905260b78844827b28344ad867d163e0b2c1b341398026003c083829e825710e42ce411f820604e2082c9f1099103ae45f835681a3003c0cc80d081bb34dc40040d984aa1ddc10d40d797522422062c9cf0add02ee2f08306816b043408f8a0d0ede283a04ec5750f29025e45c8d0e812b13dc5094091974a1e742ac408d9b2625d203ccc6d142901be6458a1680ab00bc238404d8582041460840459846124a01bc48d005f35046a44025806e00d450c8b75005e283446e810b00de037c6b5804502fa31841178227025e2df42ba84f1009a0c2418689b3004a283424e80bd01ae06ec41b402580aa00dc01a8a1916ea0114630802f141a23744d9863f139a2764037817d021608bc11380df025e2df4026830d06120dfc0dd81bd0bda035c1478025065203cc1714055906e0f7c2d887350e5e2672026c4f1045e00d46b58b7511ba0dfc43782cf06a6030c4d9817d0bd22ffc397852707be20dc688828f1b71011601b8035143235ac5ba802f141a2374085806f06fe1b544dc87b3008a01bc0178a0d021600dc01a8a1916ea28543ac853701be0c2c18680a1053e1d0c117849d10710116437899d0012102a01bc02f141a042c01b822f0a3900de0178a0d021602cc058829e806728644118dc8805f01bc017840100de00bc204806f005e01c40198045141e) (ReplayFast.packedGroup 6 0x95406c823f0445002650c8009142a010445c85371a1d0966315878104f507e60268c73193e024463d81a083b710ac2068408834715e42ba8aee823b150c538843b19e903e64fe80f881fb135c50640f994ae30fc0d1404f81b603f2004c009009e2bb450b40f7993a06fc5c240cb95be0cb2004c009142d026e3d889bb126e17ba04cc9690ea501fe45c857503b61ef440a825d00fe2cf41d18baf0a461c0a004ca1514321ec404d8575009e23744d983a507be0024081812b087222ec22685ef19ea24e466c84b10931002650a83a507be286402088b90f6226cc3658aff1afa178471387051c16026c0278d2b17260a5462e84830792283c611804d0cd225bc1748d9306160dfc07b8a15009e026c50c8a0f05d20dfc1858d931a562e4c14a8c5d09060f24026866912de31943bc8c23074a0f7c3d888b9136600cc0208aff1afa23742ba85e11c4e1c1470582f713e2050c04c8a1118e612bc6a38d4118221bdc6308c7b08ce33a46fd863d084a099c69a8d49020e03e42268a4d1b9e346456f8d5f04d6361c25a8d9b13a62e9419f87ed12ba33d446d80091bd2032c68685ed1c3e000c3f489fd097a16146ff80e1091e2df41178c9c81f328446308a1511721ec42dd833e81ef36ec31c8259037e0ddc6ed8c1108ce0d5431e83c718c212046fd80f7089a29345d28dcf054e346456f8d35006e099c0fc8bdf1b96274c6c382c911d2350446d40f79bf6120437b825906ee30441ae8dbb1b26010450a88b90f6226cc3658aff1afa23742f08e270e0a382c6958c5d1726167440285a50012117c065827d050a0dcc1b88b8101f203dc4c3873f01162f7c0628ba51a32274c63981470646198401b811c878f34ac14a8c5d09060f24026866912de18e40df8ddb08ce18f46118c1106aa36ec1bf830b1b26319450788dd1c4e1c147058a1118e21f9c1e689cf18f6023c01b826719f601a4656839d08a22c3c6fd80cf17be2e9420e89d30239041e1bf810b021e041c09a8001048a339219fcaff12120e2c4fe88950f9d0ba63bc804111721ec44d986cb07d223742ba89cd085e218c19f839d063638bc26a82b115ba0ba44b4884f10962bea19fc04111721ec44d986cb10c6217c4e688dd0aea16744028151080e0cfc5d7831b00fe27b44434099942a256c3ad848708d6026208ec5e10e0a382c62e8b931b76096464e82df0146304408e42b78c56273c348868f167629c2034c59d0876284436f877711ba28540958171141e123435e862b016a28ec49782b70fa21e9c03443a59432010404b434b8062304217cc4df06cd0bae352860d0c9217320d5c1f304362a5a0a7c5e1174a2e4c63281110355026e0278a13045e285450c8041012e0f7c58289b30f62042c175804f142608bc50a8a190082025c1ef89b311721ec43658cab029e33442bc810b0ada285c46e8b0504aa04ac2dd8401141e05dc1ff89091a16336420d843513fa1e4c0d781b71c5e086c0ab844b089e026c2cb832a85d7237449d8ad5120616ec0708dc0854f30441538c5d02ce0f1a0ffce2f074a07fa140c8cb0a8d07fe5078d671421054621d8439137d0506506875b142a0f140a0834b142d0506506895b09da11ac0a08520823b12cc6c382f8809f2854506895b09da013c3ad8a1900821ec445c89b31956285c3fa82eb0062283c324813c809f013c50a8a0d12b613b45098a19035201043d888b91366025c5a68cab142e1fd41ef82f109961ec45d8893712b6237408e879313660a0445c8639140a15e4059849903fe05443b28421141e1e1421e44cb941a285c5098a15142218e42bc80b1016605445078781087913265c98cec897b382c3828b1a8943303c62e8ba5060d10f64d987b112b6237414088ff0932196c1a44427981e28346958a151b2e236c00f86c10f2d0c9600c843c807b27c42c5803c85f323a4164cd9b05f22bdc25041a9942a28647268460821b28440d48a150b16144c45882c8809f318450b8a11009e12f4506404f809e3184508404f9c4e34ac5c9829518ba120c1e48c0f058219a44b78c65141a283c3568c2306aa102c23385e1142e109c26482df174a0c8c69a846900aa36ec3c08a1512b613b40868ceb18c218e463881bf143235f46a08349064a26b402784590e0609ac04683da8993283450781a908c3285450c871d0c3a0f12213ca0d142e28544ad84ed141e28343c08461073a100462588dd0c560f64294842709fe23e44fe85210a8a09043ad81b504461c8c0e0852a884f19944e789f685931af4213836105920c1221eca11004228a452a8d82886f2e4c5d284450a1108de21b823680df364c69a8267006e35241b78d5f15e62c54037415598ba357c6e58023040205521c3cd771425045e5c985e1022d05ce2b4838680b7285c21e805b02e505560aa819289531f6c1bb411798ba303c1608c65141a051c2548116897b2b943ed80b514261ddc3ae433f975e2ad412084bc82c734d41354117999a0cfc62e8525199a045c0b144ad939a32a44b286e90959131662e8525014634d41cc44c18dbe184a25ec3df160912c612081ae895b232c41384e08957357c6e58023040205546ad44a5974a35044d684588943343470f87130c69028e6a084231632028a24ec0b30d7221ac63144978872046433244939b3608a46de447d9a8233a421184331a6a)) (q (ReplayFast.packedGroup 6 0x45c69a8d411a92285c509829518ba0f2416086691bb611a424185a308ce01542f0807b1b7628340048a0f184a1f6c255802f0162018470540b19bf61c146be8d870a060e8203dca17193e2e4c14a809118ba0f240118c0f058219a46ed8ba5022e34ac69a84690906168c233805504ce17846c98dbb142a283450980091a82352438280b101221c1450a8a1302e234ac0118c9f174a303c5c981171a6a35046a4829518ba0f2416086691bb611a424185a308ce01542f081471b7628344ad84ed0012389c3ed8dfb00c2382c1dd847d1abe12ac250824704023094638878103ae068c15b807a8163283c611862b0d5a1e042558d5b04d6389c062837f0862104c32f8529122202cc2fc83970246102409c83d701621272062ce0b0666286404688db0452091c4238bdb1b3635f46c340b394321ec45d840618232016c2188113082604e2011ca17142608bc085813f07a20d3c05880b30af2088c12a8009142a0a7c08988dd0046209c14081ff119627344fe8061142608bc085822304aa0f442bc88dd087233d40ac4061941e10bc5d9836705322b740a8888912ce25a467a805d032e10542af848900c2213c4f28bf2804735046958b930122284c117810b174a178462e814f001204fc11183d1018a283c64f8c23088a059c69a80fd14221bdc639841f1a12372c14a83c91032376c234826b1b26044c38280b101660a7c6fd8e0b1c4e120c2d1846700aa099c25a833b1bd2236c01182011a4611640d48c1081fb2e4c0488a13045e042c5d285e118ba053c004813f04460f440628a0f193e308c2228167052a0f2440c8ddb1a5634d423484830b46119c02a82670226382c05880b3053e37ec7138351069e285408680fd03820a4435c80d5036e0f7c38e410d9a5634d45078d930e0a2e9462e8c71021a107c2388c11088609ac09384b508ed049e6118a0f1a5628546a081a0818b284c085811311ba382c05880b3053e37ec0bb8e27069e327c50a8161034e093412b8439142231c4149841b1bba058c612814d0d7a33c409382990d722cdc062837d0d2a1a442c0836082c734ac14a8c5d079220646ed8d4119d231ec2f08445086e059405181630e0a11140b2829518ba0f2440c8ddb1a5634d423484830b46119c02a8267096a0cec63d8d93142a22c405184c51bd235fc252881d0f62056c608847b150904fe50b8a13045e285409f810b07a2088c2bc82550336069c5078e2f1432283c05880b30216273446e88b9102e26cc3d8842d05620a7c0898909085e33d40a883668337284c117810b044609541e880b1016615e409f89cd11ba2854508854f033638bc10c862b085e14ac14f8a1911ba22e440b89b30f6210b415885eb06cd066e509813f045e042c111825507a202c4059857911ba283c21c88b719ea056650a8a191172205c4d987b10d962b540d584d2827f02443828dbb142608bc64f8d2b17260a5462e84830b460f240048a151b260dfc08583d10446053c05980b110322e946ed85e108ce056437b81a70456094c5078c23088a059c69a846900aa099c7138177053e044c6fd8e0b07760dbc6c68d09083e31cc0e081d303a2301c35c80d5036a06dc6be83df006e025c579830f027e37720accc9f1a560a540488c5d0906168c1e48a13029e20646ed846702160f4405880b300121c146dd8c7118f6389c14f8dfb0226382c12f8a13021602441e881131c1628440048c9f18ba36ec38288dd045e088c5c982950792053c40c8ddb18e2273c63d80b101660a7c6fd82590c5605dc7138d2b0906168c23385e1174a15e450a817106fe364c21c838704ae053467a829305c20b7420d819b127624e46ee8ccd0f2634d423480550776099c6c6836f1a122bcc1838037182235fc2768a87163e2d7438f815884bf107c23e42599c4e34ac14a84830b46119c2f08a0f184a29e421b8c151c1611f210cc10b182a2702105c2970c8507ee04681f997d2131c0e5cde507210686252801f91b6007c386879682730dfc6374091942a024450681dd143101be6bf806e81230244509810b082e04e435d86b907a105a640e89b911ba267a07ec1d103a60c9a07cc13915620e7c50c86b913722dd40b440d994322dcc5134091942a0a3450a8491142e00240e58705142a382c50981a101fa042c06c822b1c4e364c07c8dbb1bf6327c695829514f205c411f8401009a02442ce81770af2106c1a28819086a2a3c6ee82d512de376c08e846703f234d423480550431072e50a81a1142603f408580f91382285a0d0c0f91426283c53c8a1681b3237450a8a1714221b3c4da8171047e15e406c40f981f2070c50a40f9942e28542488a1501f217845d28e2711c636ec00489b51bf6327c5098d2b17260a546c98171047e15e460a8a8f1c161c141058a0f184601340d880fd068a206408582d512de376c233811d18e631ec0d08d3508d2015413383bb06de372c12c81fb0a621ca45998d0918222c0c33d801f1aba072a12cc0791abe35046a441cb84be2bca08ec9cf0c5604740fd81ca84172a3c5098b61023210e4120820a81f3285450b8a110d9e238c4da8171047e15e406cc9cf1422284c54780d9141e03f436b87810c56042c07c40d99426046421c8cf501b2280a11fc37f06a60c3c51341cb8d9e096207ace191c360f841f880f481b3176450885310396) (ReplayFast.packedGroup 6 0x24011802b009627c40a185690fc2286207ec14313e2209c4658cbd0faa15a4166403d942a008c025802b141a02c401e404b942e283c0118053004600ac02582f71431012e5078a11009603dc0b08d2b17260a546128337068a0b5462e866912de3194257846718e631ec37b800911ba1c14011802b13e228545d284450bc212b42848d931c0634d4234805504ce350407e8e0b014609ac50c8d7d0e3a20740188d471b0e14cc60883251b362b7c6cb848f1bd237942638e27070503f650781030872285462481c5143200041d488110f621a043f2856880b337a447488ef098e03f2025c0230056050450c404988620e5c2ce402b804600ac50a804b0092285a025ca19136622e43d8803300a614dc2bf8a0f0a821252024cd7d1a562e4c14a810d18220b041a282d518ba19a44b7837f0012008c0158a191366285445c87b10066016436f804b033a0d4c0df8ddb08ce18f4506865d0eea2dc44108a3b1ada31e44f6862b139e23743828e0b018a05346c98dbb174a33b42f082a7006e099c0b1807f082e037c0b2810f02e201241e04171900a281c49788f913dd059631586c708fe36b203fce271bf637cc03f836e82c7040c19881551be601fe03f8af2809700ac01180590eea15d41bf865f1676043414b8431029a2834232859d11c60ea41d580b919ea043c51a813907ca012a05cc37f142a28643d889b3117224044848ad516de1fd416d84e906ce0c0c05987c719be32442d480350ac101666958295021a3044160834505aa3174334896f18ca0dfc50a8a190f6200244d98d7d0046031401586df029a364c5068a0f184a040c0b083550816119c31e80b9052e283c0868a0d02060dfc0048a19004600ac36f814d033a31e443789c107ca012c02c40b99c161c1446e819d18f227b405c886f06621d540df8df3102a14944c3803715e605567138dbb15ca0faa06cc735017103164d78957055d025e18f8e27043e0b2c6fd8dff06e900ae50b80230056014c50786d50eb2285411f80350c96195432b80d88057285c0628d2b14221bdc6398b93021a30441608c5d18ca31ec5d285e1060e380c69a829509b212bc234834505aa25bc233805519da05345068dbb001228540158e0b0e0a03946118a191afa35040aa8c9d037e00941178b751bf6025c1ef87891c4e07da0aacd410e0a382c0a68b93021a3044160829509b2317463284af14221bdc6398c7b174a17841838e031a5634d4234834505aa25bc233805504ce36ec00480a3003e09ac0468be9098e389c0e540e58e0a34ac69a8469142236ec081816101ee064c6c68e2715ca37ec1dd402b942a05c41bf80230aea28440a6810d141a31242188297143226cc3d8859d11c60e5c1d48455021e00ac67a8cdf16ea242456a8cab012e0c0c5b784990b521fd200fcba5172617841838d091a56007c50a40c5829a2e4c0868c11058231746328a110dee31cc63d8ba50bc20c1c7018d2b1a6a28340048a0f184a05843f68d8d01ca34ac50886f718e62e4c0868c11058231746328c7b174a17841838e031a6a05345068a0f02c230943f68d8d00121214076824f142e284437b8c7317260b0462e8c6518f62e942f083071c0634d414a84d9095e11a4135834505aa25bc233805504ce36ec5f484c7046e05840818d9301ee05dc5ac83ef1afa106c04688e91bba0312072ca170e0a284437b8c7317260b0462e8c6518f62e942f083071c0634d414a84d9095e11a4135834505aa25bc233805504ce36ec5f484c71c16274c5078161184a364c1c980f707de02346f28e1f0586127c154880d097a37fc7008dfb15520ef40278d5d11e635f4474404f81ca013a0a6c023001204fc50c401f803e0fba09fc9cd11ba26cc40b863e821b285c08682df004615d450a875b05d6256c276803502e228642a98baf05da2dd405941179432205c4d98406821b283c0118a1700622862062c8f300f7389c19a4023804601ec0628577142a22c4506895b09da286423089b3182e239c30386470c02076429d40fd8652072a062ca17141e01ec0118a0d143212a40d440b1942a256c3d387dc81232b3c4d0407b818a28644168d2b012201ec50886f7193e31740118c0f058231946398c7b199a34d414a83c90cd2376c23484c9141a35046a48155005e35f46c38d9d0906168c2338055131236ec5f484c7142a002445c8817016632ac04b87b112b613b43fa8e270162283c3568c2310aa21341f7859911de14841ea860d16de382a058ca1300f628445778579004628340eb8a17142a05c45d7838f142a28344ad80b114310316048807b193e34ac50886f718ba2e4c0118c0f058231946398c7b199a34d450984c9141a35046a48155142e0a541e486691bb611a46dd826b174a17841838d0901fa01ec5088a13142e28540b88023141a068c0eb8baf071e031207eca0f18461ab4213808d17261bdc6a08a17181e0c1c684842717d2364c1608c6518f6333414a83c90cd2376c6958d3508d2120c2d1846700aa28646be8e27061a0f6c12883f2818b2854506895b143202c63ed8b5c80f702c43c08a17004601ec2a789d1142a28344ad84ed02e203140b8837f0f02197c5978859109a02ca062c8dd142a286440b89b30f6202cc3fa8851109a2ecc13482b0816728644d988308163389c69580910046327c6078b93174a)))) (q (q (q (ReplayFast.packedGroup 6 0x289a013c009142605f40048a130316284c5088a0f087203fc50c801f001206144dc8027082e2f2c4e7899f00e22dd403e839f0d71009e50c801f1372284c5088a0f087203fc29b8a15117200240c287b116e2070c46e8823104233d46a98c0d027607f2011c4570b76150a00fc01f0012061450c8023004e060c17b8a10804f20744f88b388047286400f881d00120614509818b02fa2dc4508401f801206140118a1706fe0124019801f033a273c1a9821700aa2834013818308ae01a2013c02b142e008c019804906fe237450a8a190012061400f819d06a606fc5c9829518ba0f2410b805518220b043348ddb174a283463285e119da059c69584830b46119c6a08ce90866099c69a8d4902b601440dd89ed13661ec406287051c1636ec6c98b71104228ec325875500b6012c63886f7039e073413c8c07005e28d43c8802700fd012e50a802b1b26008c0198e0b142e012450c801f001206141bf819d06a6085c02a8a0d1a5635040df8b93052a31741e48c11058219a46ed8ce9174a31942f08ced02ce34d46a484830b46119c219826702b62dc44108a3b0c961d5402d81471c4e1c146dd80bb00960ee4135812703f5016e0dd89ed13661ec446e80c50e0a10e40b18331005e026c2fd401f801200ac0198a17009228447138d2b1a822e4c14a8c5d079201cc0be8c9d1bb633a4241896f08ce1bdc0c18c730e0a382c6dd8ba50bc20b7c5068c11029e33b4183814702ce028c69a843304d6039413381f91846007c04640558eea197404a40499a560a5462e84830792283c61283370cd225bc6328a1700661c1470580231b7600ac0048a15087228640188063141a30440b083551ac2102c23380550376012406c833118e20ffc7138c9d1bf62c3c22b847c80ab34ac6a0829518ba0f245078c25066e19a46328023142e28640188a0d02c230441aa840b19d2120c4b784671ac2018c019802b0e0a382c0048a1118e6060c07b820f161e34d421980a304ce09ac0aa4049941e10e40c081cf039a301c66e81c90f2100ce50c880f00ba285c0308023001215d41bb8a0d00b61de40198b3b142e10c4024859d11c601f41d480b919ea043c51a8051027100ce030805b001206140158023193a2e4c14a8c5d0792286450b8377141a053c40c8ddb174a17846088ced054e34ac24185a308ce35046748d3500aa099c6a48575136628543d888b906fe10c414b864305ca203c02e80c51b76364c5088c7308a6060c0bf86f704d62fa4263803305a20712019cc23003e02346be803311d204044f6807b11e6211c12e84e90fe6082202dc02b00c232745c9829518ba0f2450c8a1706ee28340a788191bb62e942f08c1119da0a9c69584830b46119c6a08ce91a6a01541338147004615d41bf8431052e190c172880f00ba36ec0048a0f184a350c02d806302c2028c1358be9098e017c3bb8b3b00de31c4252808d0d9a018c50a87b1117210c404b806b070211ca035c29706fe285458b894d01ea2dbc27486810fe9017e507837f142206040bf848501da017c2398b41038e03cc035406f8302073402f4061801205f45088023042a061c10b8a150aa222fc50b837f086204e41a98a1919ea0da4187815b0aea1ddc6558665128602e201dc7b1136617ba011ca130012061c0158a1706fe06240be8a11030a01840ce83530d7217841098ba50e0a382c6a08c7103162e4c14a8c5d090634ac64f85a31b760f24048802b0012284c0be8a11030a01840ce8a17030e0dfc1a986b90522008c0c583b1011e0cbc4e7862b0f020a245b385e104262e9446e87051c1635046388b93052a31742418d2b193e168c6dd83c9029604446788439007603cc632866919ea34f463d8ddb199a119c6748d350866099c6a48e2702aa2b941358dfb1abe01e41c68bfb00dd0246026841f036219a463d8ddb0846028c2338ce90866389c1dd8dfb0d760f5c24e4061942e0dfc0048a1302fa28440c28059033a0d4a02cc2130225008e6958c9f052a31741e48a0f184a0cdc3348ddb1a8233a40048a13142e120c2d1846702fa31c46328c7b031600ac2f084370846028c69a843304d6099c08c8061004500ae004818500b2060c537802a809731746af8429014500ae50b8a0f00120164015804b0122060c50887770aea10e40c2875b0e9e115c3fe4091941a115c0954059805604fc50c404b801200ac50b817d042a06145088a150aea1ddc15a804b092e29e421c88e319ea0562025ca0f1c5e045a01ec091133500ae509802b001205f40c28a6e8057285c50780091426062c0be8a1113a2061453c88e31432205c4d9899e8047382c382815480130024011802b13e2012c01e86df142a050c50c881d103e12da01eca150012008c015804b028627c401e86d5136a067c2898a9c807b00ac50a80090046012c01e8a1101fa364c6398779028617845d280c50b0627c44588d2b17260a5462e86f70792120c0a7807518f612bc4b78467021a07ac0d687d5105e2cdc3d388e5016213846088a171a8223342128ce91a6a10cc13387050f3e389c50c8d7d016632ac40889b30fa6351c7168cad124624740838e0b00b2285c21c840280b3308c0928d8d04d6361c6cd8059004a1cec3978dfb06362ebc51b839880b3327422c80591bd22c5426380cb039501666c48d93006e2bcc02c410d942a) (ReplayFast.packedGroup 6 0x184c08282ad0b5a146c2704027804e060c0c282cc811b0ae450a4027942e009c0048a170872036411e8103142a237415c83b5035e038467a851f1431009e4db808d136e1634465843900122bac08188bb1432204c22380fb142a009c67a88a701ee0c54201859d11c61ce464d80a9032227f4047821b077e174a046c9f1011903ee21c810301c233d447f40f9801220741878b27142d03de4db8a2105421d22067c11b04c902f63d78d9912050276508862b0f021514385407b92d201ea049c55106f23652046c827091102164e7855b134101b600489f11426042c32689f1142628644d98a11139e01b447183ad09ba02bc046406d942227c4509806d143226cc0858acb13d627943e88a15114e1ec465588dd019e24246778893113627f46e98a0f09fe2a52036c39f1651017e0238514808726dc20c404195ae057a015c0410165001650b8005141e0c2c0214005800a176c004818b015e017c27f806d0b9e0c2c6e68b99057e0d6444a8a1506d628641e2850500562834566810b069a05dc201868302da2c2a036c59b0aea25b451c80b50e5500160028a0f0616010e50c8009046202bc0c58c3304ae093408c8133142e00c450682bf173228541b5802b0e4e01b4341402b800e09d2002c02b061602f40028009015e283451c85751432111c4d98d6f01260d9c46e8a19001202e40c589b3141a08c408580430109024e50c853301f20a6c3e140858fa2354a002c0bd061600ac50680091432111c05c82310316042c0218a390aea02bc02f88e3075a0ebc00289b3143100166b7809d06b602140c8808f01f20d9c0028d53062603dc56680e1007e17940db809313f103e62ec8aff01f2186a04eca19141a28e459f803900ba03dc1b3809d15fe03e61c48891063103de6a9831301e72b341f340bd861600ac50680091432111c05c82310316042c0218a3901e6238c1d683af1366188449d8009017208c40c58a0d0216010c057834d1472017c56a8903159a038415d83e7171a02f40618a1506b637cc4ab8191032a023c508870b13922754208838906bd03ce5068a1913661884223810b142a08ec50b812b01a22c9c62584f515aa0e6c47d852d1411010e5068043017a2c12015c009015e00ac02fc2550ef213e2015c0090172062c1188a1900be111c07980f913fa00ac07f83df160a2ec2015c0f90012017c51c836700562852079c0090616040202fc0090616040407c800901e6017c50c80f701f227f40048b1f01fa2864455857701f626cc50c40fb899a363c29685a10b9e017428086890d0a203c504892c80bf03ec07f805f12b62852080cb27142d03fe50c88ab01fa26cc26640fd91320f1207dc5ab0b5a19fa07cca190a660e9450a40f7942e0c2c0048b27112a0f1207aca1512b623fc162860d022903ce5bd864912d903c64e784ee813704840c3809b183503b64e786f081cb1b7c4e7881d13e200f204dca17030e026c05782310242089c61e8a19142a1ec44d9837f164e0d5c1b6830f06f60dac655808901f6284454f8253004a283c072864901b903964d980fb1422048405c81870462283406a81b702ee31d204dca19142a1ec446e89b302420df4118881d05ee20444538cdb14221cec37487371956285c54f86d9004a037450680d51c5a1d342f2840305e210ec04d40dd92b60d245ae40938126313a06cc0b9001103464ad8bef0b75015e45f80571431033e50a810b16521f4450c88a700af28543d8838a8087283420b8056805b010c01640cb9a8207d2048cb191b260242016c02d05cd02ee1168d688173285c50c8c97144e285204bc3e3122e2422048c09103e2025a058c8531b25028e2a5854c8137283c359869b08de351204bcd931afa286457982e30926211a04ac0cf1c8102466be8037163235f450c8af305c60e54381407f80fe2832046c1850e7a129a03fc4eb03b101566c98203009201545f482e31afa36fa02acbdf00a901f650a8a19103a393436c84e480df08bc08584f30ad901866be806f14310156686830100a9014e01b803317be274c025849f0552014c0308d0c80ab014c02a83ca80f337944ef804b00f2128a03dc9cb0c5d01e6154870500a501c6686805280df2bcc17181e90c31002e1fc800a80d70fdc005406197d22bcc17181e900c101a66398a110dee0b5a031c5db1bdd018606e82071b35017e5068b1f07ea0d9a02dca1313e2130202cc04501c6081202ace1f0585014e70f8e3680a334dc234404b9c4e0b2a024cb4305dd00ce31e82ee805f10c40a8402b8eb60baa013c01701a1008e35386ab09c5007e6cd8b171bb1002650b8a151432007c00481dd14190026004802b030600240158a151432007c01385750a6e22e43ac826100a600bc5078a110eea383410880b514fa008a015c0270aea009c017802b1432007c0298009030a1d6450a8a0f150214dc69484170c9602d4078402b9432007c4dc8033004e014c5078a150afe22e4004818500561ec41f4857910e623742ab8df316e61bcc5914033804e007c0298a0f1c1e00be0138009042e00ac00f8a19004e00240c289c3031627c4112402b803e08fc50a40278012284c0be8a130012062c50c801f001206140158a131422273c0b4837f1372009c29b8a15117223744cf830f01f2042c32e8ab5023900ae5098a19003e002450a805916ea)) (q (ReplayFast.packedGroup 6 0x27c45938a1514ea0db400e402991ba00144d9863f138a272c01a803105f61ea45d889fd126a245448685c7062e009e50c837f06ae2dd450a89db15fd001650b80090dc228640028a13004e001c50682df141d009e0038a0d0062285a010c95b0a3d007665580dc800f00740038a13000a00246178a11139e042c0578d731646286200ec81d1431001e50a8007003a283c03d8009047a285c4f887790b1a00ac010808f0572237437583fb1422286438e8447114e2ce43c6845d136604fc13b826d0166061437389d909161b6460389e30aaa14346058e2d146a10fc2e48143018a0c1405f891d1242220434c84010d5e03a41e0831a800f285c00480b9047a001c1ce8047030a00a458240078042023c00e800704e6009c1be818f075e03bc017844b0dbe26342278a111892201427a892906c20a643dc8c04805f009c00480b908da00a61ef8a19005622ac0a94027800e002401380a9015a29940108273003a283c0008a3b030a0014014801d141e0014036802104e6000451d851700121634047844b0ad2301c2d3844080531ce419c805b1421009e1858b99143200bc021800700122854185837f14322e64010808f03220afc139823d003a283c3bc858d0056009c1b4810f00722cfc0148a0900ba015c50c8895136628541858021011e0dfc0bb80091432111c1b588ad000e061405c823d00560c7441a808901ea38b40d98b910262025404f828680af26cc031883c8087001c0048a15061628642238b9906d622b4010808f032209cc11e801d141e1de42c6802b136e03dc65b8835008621541b48011021e00e459f805d1412018c44a80571c5a03d444b8cf502622e54224843502d60caa031c5a10b9d00a60878028800f00240238a19000e2852023c01d141e00145768779005600844028675000a02d432a86570fa228541bf830b13e2011c136871c808f163443d8a150146023c11c8a090db20c143d38299064e276408484810fd6284437f82c7013238ac131892e808700ac02389f10086238c0788a111432229c50b8021011e002422382b91a1e02cc65589b30fc204fc1f6886904da077c373886b180e0cac36c8b99146a0d0c5d48e2d1762030c04140439432011c03b80090056011c50b802117320dac1bf82bf003a286403189f1011e1674033804304e62ce2021ca19142e10ac21a89f10142283c0a18a3b13e20d842b4813509a22a740be804280ef03945084067848a351c193406393e2152c13f81a503d605ca023ca190042023c0048191008e0d1c5cc8a16808f0d7c017802780121ce405c8a19005600840478a17004e28442d284811712039c4db8cb7180e0c443a483df1076225c06988dd0686035a013c0271431010602380c70b5620f2013c00513e200ac010801d141e1dd436f89cf0b2a26cc38e8027033209b451d85928057207450c4021803a283c01586e7004222442c485128043002401586d5047a008443483df01b6061436f8a1103c61bf44db8077071a2864374801d141e1de42c6844702a6223c4468589049217442b48943054a0b6424d402194320024015823d0dbe284437486e7003a283c50b87790b1a27c4046837f0082008450a828f114e1b644d984470e3a02cc6558c0b067a340441f80630b42033c2ea80c105fe12e2020c02b0dbe284436a80091432007450781850ef2163450a88a70082286411e8019070a021c0f28cfd19f2022c03380e1136e111c0598343014a03242ea88dd09fe2d92020c365136600745078a1706fe002401f800300561b9c37486d91432229c36f8a1113c608f422380b31956237471680cf01aa091414880410df1035650786430876035402087a3037103560968a410db9033e07080df0ff5033650b84310415023601586e90dce09fc50a405f9bbe0ddc608402b8056207450c402b8056017c4f88ad1133a26cc50c405f93e200f202bc891112a015a015c02b05ee2862015ca1514220074507805f142e28643bc858d090200240c1830b1366111c4538c97000e116c0158aff080223747168c9b112a382202fc01d141e002450889e3146a000400280b500da230c2b485010ef22d542c685a70ba900be0048a15115a204c65589b3106a218450b8009000e007450789f10aea2c1c46e81290dd215a42ce8a3b005e0be2013c8e51b55007606c89f101fa28440048a19103a02344db8105003a0acc15c8a14803b27c407e8a110012286440e808d136e04146a38325088e237406680fd1422009c02f8a19103a27c46a3808d136e007450a8749067a0c8450b40cd86ca03340188a16819b27cc11e810301fd023650c881d004e03f450880fb0012278c4f8805f088e26cc04680d90012278c11e80df082e3184066886b023e1f844148100811b023407080db01aa0d6c08280cf142a0a2c3a4833d1a06285a067ca1913662374481893b103a284406c823d00ce000c067408d8012036411e810714c602340d741078dfa19440c287e0820b06140c18a9c820306141e140ff8d8603fa07ec0fd143103fe11e81030f160d0207ec81d13e226cc46e8baa81f700245758a1680bf002402f8aeb142d017e187830b11ba2864004823d020611cc1be80d51a42111c4088b4d0dd2285445386d91956285c7168439006233d402f812e804f28540138a110dbe273c4f888270012232c4548841000a) (ReplayFast.packedGroup 6 0xedc12d817a800b00141d940138012001c0578a0d138e007400a400f8002001c004800f1426004c0be80af1836048c09c400f943200240008023141a00b400789e310d600aa016c001001200b45068a9f142600c450c402d801200040088aeb143203640d3802f017e364c46e89e30062285454f80a11822103c03486f718ba0f246398075193a376c25d84471366040c21c8d7d047a22dc64b8cf50076028c09b893d122e2e940278d2b011e3574233807105ea00b2017c0090002004450c80d9034e2bac05f8d9311ba08dc4f18031142a2a7c0508c11081e01a437b8c5d079231cc03a8c9d1bb612ec22389b3020610e46be823d13ce27b4198823319ea00ec2ce84031a560c6c09b893d17ee106c23382bd174a013c17a808f004a01c401b808c805b00dc041402380462862015c00700122c9c41f8aac802f325c00440119b76001e004802d000e284c04d8017015e0024000800714262834118817d110a095450a8a190f6226cc453871d00222b2c03e80f50056161c13688930491005e00080090022001c509817d002d00b60008009000e284c118817d008600040038a13005a00bc0918a151432229c1258253007a010400480010022285c0038a13073e076c565802902fa08c41218a4706fe09c415f804b1869010e05788848083001c00a402f800200240038a1302fa08c410e8043044500b650a8001000e284c0be82b901a9005e0368094802300441bf8a16802300240008a19000e284c0be80af002215dc00b881d114222b460d8123002611cc1af4017800200240038a1302fa306c05788cb142e0a0c1b58a150462221400a82910712291c6dc8d01143220744468253153e283c53980b507a2283400889b3044221c415c895b00fe01042cb887f085600b2008c89914320044003802918ba327c5d280e30792285c6a08439086201147058669008e376c00b8071005e2ed46fd8705017226cc05e8a150fae1f5415587e312b634ac6ab8a0d163201ec02a40178022005c50b402f801200040038a17002200bc5098029142a017400480af14250176561824b086a10ac0be8231043a0ff4121837f0506291c00a8c3506c61f64025c1e708c611d425f8a5d106e0f3c1ef8148808702ac01ec009014e08345fe402f800200240038a1302fa08c40578884802f273c21d84390862283c3158e3105a6005a00fc009015615c200ac0010012284c0be89e3005d004650a8d2b001200040038a13005231745d280e307920b3c64f85a3057200446fd8ac30faa1f5c6a0817d046228646be871d016626cc04280731bb6075400a885301622b4404c82ab0d7e1f8c4ad8585141a30440ae807b0f1208d40388d57003d005e4e78016803f2c646748dd7010e2f7c0488be900aa36f400f8078802b00f4137809e80230024000817d046200a41e080d5081100060008a16801b002404d84728003002400680c3015e28441188043019e273c00880b50232042c0908a0f141a04e450a858b000210ec21880c50c5623742ad804b013a051469d40018012030c008810b141a02bc0068121027204645078283142a162c2bb8007117e291c05a8a1906fe28441188043019e034c0c286e30dca156c442877b000209143d2835b11122a2c00a805d14a2055c30f87250e3e0a74152884481a7286450880cf139e02a2008ca190022002450881850dbe306a008ca11019e273c054400d819e28444e7800d0022034c0548a18818b28444e78a0f018a11e206ac009046200a41ec83d3035d034e00481850dbe00ba00bc55b0079004e0048013002e061c01740cf81f22862064c0910049031e59380088187284450b8a130dbe273c50c80c3006a031a050c00914261b7c4e789b311ba325c05040c78012001c59340c396ea02a2003c007018d003e004800d001e004406181bc818f285c50680231431031635e84da8187007416f8a0e81830014076409b800a026a042c0050109014e002805280f3001403c4055800a015201ec005007902fe002813e817b00143f040bb800a18fa05cc005178902a60028b22814b00145b840a3800a1e32050c005133d027e00289a4813300144ce40398072002204bc2c10696013204aca1302161db2019c1790065023e022834b046901fe0f787b100ee022403f40498546328c024407f83e6283403f813d04822aaa046cd931aba2bca045cc5d00e1021e0198ca30545020e57980259bf62fa425a8e0b1bf61c140124081907e2d6203dc0071b7501c65088c7302dd012e507862b1b5900964e98071004900560538015010100960128005009501de45380ea80cf008c50c40659236025a031c0bd1431016e0be80ba80af289c50a40478cd202dc17940438f022b8461e40358612002450c830b061e00d4032802f0dbe2dc2012c025093d00d60c2819c805f284c5bb8c1a805302e40044025800a0aa2011c377003b008c00e81bb1422009450b4023803a001400488dd136606ec17e8a110046001400e87e10dd201f2011c0af153e28542a88a0f03da1ec43248bb101f22ce43c688350e6e272c01183dc803b285c0188a0f00520072015c8dd1366256c65582fd098500a600489f1006a0da409c8005013500760188005003a009450886bd139e1b7c0f084db001227c45938a470bf21b1c23c401d806a1de432480310692121c5b980090052))) (q (q (ReplayFast.packedGroup 4 0xf72009c00700122c9c184801500ce2832006c00700122c9c000801f0019002e00380010016007c00680c6801700a450c88dd088e26cc50980c10016205c04f88531699002e5d280111b263274002802d18460fdc62e86691bb602dc03883a718e6003c0008d7d045219ec02f819300a2032c024800b06fe0334000400b804a35040304005805a0132000c0091432000464b80568003004c50c8b75005a308c62e800b000a32741fc8a19002e01cc6ed84bb03aa35044d98a1311ba02fc05d8001000a35f464e8a131a560074008802d184631741fc80731bb633a46c98c73001e01c456c81f50066032200ec097143100060008009001e278c1bf88dd136600b450787790862245c48f89250cbe1a5c29480b5141a111c4818909159a0f9c202803917ed005e50986df002e0292009c0050026364c0038009193a31740168c23174a0164593803500e231cc0568473143235f4509870500ce00040088c5d005a308c1fc80590cd2376c05b83a7001e37ec5068c111892377c6958e0b00a5004e50c8005017e284a002ca1911ba001c0008009005205f4009806f04a602bc085817700b6024c0f38231001e26cc50a87b1192e0dfc03b8089036e03843c480c7001a00e404d89c7004e00b4507851f004218ec03180d1177e020400286b302ea) (ReplayFast.packedGroup 2 0x36a43818ba915aa03cc2c2401f803e00b4611800d000a01ac50c8017031a32746ed84bb08ce34aa00fc2f5004a2bcc00f80d90115007e0068c9d000a00b46118a19002e06346ed8d7d006e34aa00ec0070012003c0058a190026111c50a8b27061e0c2400a8ab9015223740168a0f0ef219240108bb10cd6)) (q (ReplayFast.packedGroup 1 0x2c5938309002a2ae40078a1913660c3c6be8001017e005c0548d93002600fc50a8447107e019400e801f0012003c46e89b30002006c00c80031b4e) (ReplayFast.packedGroup 0 0x50b8007001200440068005193a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000400000000000a000000004000800089014000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000400000000000a000000004000800089014000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000400000000000a000000004000800089014000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 74, 76, 84, 87, 91, 107, 122, 157, 159, 206, 229, 231, 234, 243] 0x804a00000400000000000a000000004000800089014000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
