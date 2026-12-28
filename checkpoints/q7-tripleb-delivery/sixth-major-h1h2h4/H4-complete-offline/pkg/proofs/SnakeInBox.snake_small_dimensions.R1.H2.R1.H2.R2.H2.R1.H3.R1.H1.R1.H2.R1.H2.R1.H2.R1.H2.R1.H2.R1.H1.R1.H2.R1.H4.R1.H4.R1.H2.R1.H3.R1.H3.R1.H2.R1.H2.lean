import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c32863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3746d89b)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x1822c4578ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd7da8248)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3646b897)) (.fork (leaf 0x1ce1bc33827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee39c71867)) (.fork (leaf 0x15a2744680d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120810)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe35bf24e)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ca1d432863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x6604c)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea394628a5)) (.fork (leaf 0x19623445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e80c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x110619268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12681c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c45788f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x16626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc39837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb0d5a2b2)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13224444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c457891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb024a)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x121892)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d432855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe65c5388)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b45582b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11f80e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da394568a5)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x109159) (leaf 0xe05b9370)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b435865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa25449815) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd45a1246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xed5d3254)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0xd619431843) (leaf 0x12c828))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca38c52865)) (.fork (leaf 0x18622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbbd702de)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4578a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd9dac248)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1be35c63897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c63867)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcad8e240)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ea1d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba354668c5)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x128820)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106605262))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd259d338)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xeb5cf252)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 9 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x87)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239462865)) (.fork (leaf 0x19226444809) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbfd782ee)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c436851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c456891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1422644a889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3182b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a22c448889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xced96242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc6d8d3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844e891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc8250)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744888d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12789e)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd5da4346)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e639c718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xeedd63aa)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 17 7 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xce19431823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea39471865)) (.fork (leaf 0x12622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc3584f) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd8daa248)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ce1dc33827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc32835) (leaf 0x13683c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe3dc037e)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ca1d436865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39452865)) (.fork (leaf 0x19623c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x15e2ac5388f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x13a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd1d9c244)) (leaf 0x37c3f8600bf1742d84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1171a1) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x85)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3a472865)) (.fork (leaf 0x19224444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11d88a)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x108a0f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1ac3182b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcdd94242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e899) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe6dc638a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x11620c05803)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xc658523e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc578a7)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba372)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xda1ac3282d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd55a3246)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xee5d5254)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635469893)) (.fork (leaf 0xe619431843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18624c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d197) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12589a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcbd9031e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe5dc4250)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca1d432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc4581300)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdfdb836e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615429813) (leaf 0x123816)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x10c177) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12a8a4)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x4f01e)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3b472865)) (.fork (leaf 0x11e23445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1d439863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12e25449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x122814)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21dc33837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227448821) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac4582b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc7d8830e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe2dbe24e)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3945686d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215429815) (leaf 0x124818)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021f42e83d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b8a6)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0xce19431843) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1161fb)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb956b236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba15426845)) (.fork (leaf 0x1622bc56891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd85a9248)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c63897)) (.fork (leaf 0x1ce1dc33847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x19222424809)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44680d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120890)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec5b8b3)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe3dc024e)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ca19431825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x6704e)) (.fork (leaf 0x1722c454889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea39462865)) (.fork (leaf 0x13623c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11e88c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x110619430))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12689c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2c45782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd159b244)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2023846e8d9)) (.fork (leaf 0xee1cc33837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x10815d) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xd619c31843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15224444809) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11d80a)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc48831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1b43582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0xcd593242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1d432835) (leaf 0x118629450))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1b235c6a8d3)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe6dc6250)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c31847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f88e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43a839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xeddd4254)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6354698c3)) (.fork (leaf 0xd619431823) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14624c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63746d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4688b1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12581a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcb58f240)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0x107147) (leaf 0x1da394668c5)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1288a0)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca1d432845) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdfdb824c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239464869)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd2d9e33a)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x106a0b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1662ac51883) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a824)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69853)) (.fork (leaf 0xe61ac31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4e01c)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239452865)) (.fork (leaf 0x1922a444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc05792f0)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f63cc71873)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdcdb2362)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd618c2582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5382f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcf597242)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c728e3)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2744888d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc758730c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1622bc568ab)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x144858))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe25bd24e)) (leaf 0x1151cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd65a5348)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021f43a86d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11b806)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12b826)) (leaf 0x1181d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x14622c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd95ab248)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ce19c23827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b44682d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc73867)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xca58d240)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc2a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe45c124e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235462895)) (.fork (leaf 0x1ca1b432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca31452865)) (.fork (leaf 0x15626c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f23c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10c151) (leaf 0xd1d9c336)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16629451883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d2394628a5)) (.fork (leaf 0x15226444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbf57723a)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e440879)) (.fork (leaf 0x1622b454831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdc5b1360)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xda1ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a228448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xce595242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xea1942a835) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be36c6b8d3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe75c738c)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc6d8623e)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de39c578a7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12781e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd5da4246)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6565234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xee5d53a8)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe619431823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3a472865)) (.fork (leaf 0x18628c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6589b)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c457891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x110197) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdb5af24a)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1541a815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121812)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe65c5250)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca19422825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc4d82302)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xe05b924c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43582d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615429843) (leaf 0x123896)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b875) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xecdd2254)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c69893)) (.fork (leaf 0x1c61cc35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5b036)) (.fork (leaf 0x1722a452889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da39462865)) (.fork (leaf 0x13623445883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc157b2f4)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f636c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b3364)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x122894)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844e821) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2844e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe2dbe37a)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622bc568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10e195) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x124898)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da394718c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8569236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x10f1fb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf05d9256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdcc1ba83068a2b274c3cc896912a1144e27a88350a23218418a450f8ba2286a286c2e3060d142e30788f90bdd142633e8ab70ced107e203841f139613f2283ca1f144e12b4019820c8a0b049409383128a0327344e084b289fb1e444b0892c89f71ffc401830c89ef287c10a8a65042113d641882d7106913ce1b68369060d13c61b8836f060d13be248846689bb0fac1f884cf8ffa22b2265c347069a0c4a1c7c32d071e0e0c03b449f9d463aca1e1c3c31a01126e1e18cfe89330f0c67e4497878633ea243c3c319f10d861b08c1488f30d84609447586c23042237c361181d116e1b08c0c86f70dec603445786f63012228c37b1805113e1bd8c00889b0dec5ff4387870e2fa2225c38717cd11161c38be4887b0e1c5f14435870e2f82219c00b17b110c61d08b86885b0e845c2441987422e0a202c3a11701100e1c48b64872b0e545aa4401872a2d4a1cbc397168d0e9e1cb8b4486fb2cdc1d3837d16510fee1d38b2487f328642c541559426055204fca17013d024650980908097284c02543f7938215e436c43f585be119a1f6c49107cb182433d43dd8cfe17ec32843d98f1e258449743d18f1e25843d9407380e60c1a1e6c32d0ade20242b143cb823a28721e3cd150f3a345a1e1ccf5000233da1dfc7ef0fe628ca1ddca1f0516184c3754399810201da1c9c651153a193a1c8cb5d16be15ea1c3cbdd06762f7a1bdcbfb0c2a2ff21b3cbeb14be2fb21b2cc170c6230621b0cc0906a2302a0b9cbcb17922e8452d8ba28017002c5dc8bc680170eec0b983a117120e6c5bd839916d60e545ad836706ca0dec1c3839106c2002c7588eaf15d5002e0058af886c30d84583439187222c421c3c387163d0dee1bd8b2e86cb0d9459f436787262d320b9c3a107360e241ca8397173a2e7c5c58b8d170e2ddc5bc8b6d16ce2d545a383bf06fa0d9c5938b2916462c5c0b98b14877f2cdc598810f14390eee1d0839b07122ecc5da8ba117460eb45cc8b8716f22d945ae8a4d16bd0eb65d18ba11716295c5c643a7874e2c4c1958b14874f0d9c58b43a196fa0d145bf439b87120e645b4438987360e841c4837d06ce2ce459d8b33164e2ca45918b1702e22c521d0c39716910e6e1ca8b5687330e641cb839316950e661ca8b58872f2d040018b42872b2d3c1968b5087270d941c48b3c86cb0dec1b28b2c86f70e1c1bd8b1c870f0e441c38b0e87230e441c98eaf1d5a2ba21c9c00b15ed0e461b08b0487130d941be8b2a86cb0dec1b28b1a86f70e1c1bd8b0c870f0e1c1c48ead1d562b9a1c4c00b15e90e1e1b08b0286fb0d941b38b1886cb0dec1b28b0a86f70dec1be8eab1d522b921bec00b15e50dee1b08b0086cf0d94584836706f63a9c7528ae086f7002c577436786c22bf21b2c36506ce3aa47538ae286cf002c578436595fe0d8650b8afa8017284c576400980122a6c005435d80122a64005435b80122a5c005435980122a54005435380122a34005400780122a040054005800a290c0034351800a29040034345800a28fc0034003800a28f40034001800228ec001433b800228e4001432d800228dc001432b800228d40014315943228545174313942e284c516430d942a286451543079426285c5144303941e002a180ca0d00150bf6505800a85f7281400542f99312002a17bc8e500150bd63d8800685df1ebc00342e98f56001a16bc7a9000d0b563d3800685a71e9400342d18f46001a167c7a1000d0b363cf800685971dfc00142c98ef6000a163c77700050af63b7800a85731db400542a78ed6002a152c627000d0a8e31280068543188c003429f8c3a001a14ec61b000d0a6e30b8006853317b400142978bd6000a14ac5e700050a4e2d1800684ff1684003427b8b3e001a12fc59d000d09662cd8006848b166400342358b2e001a105c595000d08262c98006840b164400342038ac2000a0ffc55f000507f62ae800283f7156400341f98aae001a0fbc555000d07862a9800683b7154400341d38a9e001a0d1c54d000d06862a58006833f1524003419d8a8e001a0cdc52b000505ee293800282f3149400141778a46000a0bac521000505ce28f800282e31474001416f800e146c002416d800e14640024167800e145c0024165800e1454002415f800e144c002415b800e144400241498006143c00041458006143400041438006142c000414180061424000413f8006141c000413d80061414000413b8a020022097c4fd0011045e27d8008822b13dc004411389ea0022075c4f30011037e278800881a313bc00440c98932002205cc3fb001102de1fa8008816b0b4c00240b3859e0012058c2cd000902be1538000815b0a9400040ab85460002054c2a10001029e14e8000814b0a4c004409d82f20012047c173000901e60b7800480eb05b40024073828a0002038c141000101b609f800080d702e40024069816a0012033c0b300090196058800480a702bc002404981560012021c0a9000900fe0538004806f01d4000403380e60002018c071000100b60368004805701a4002402980ce0012013c02b000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2116141825a8e2b36ec38a8dbc907f0bac1788306905f036406a83069057229c56888ac8123286c2bd8090904731243438c4a9043102c183481d8012140a08fc11f14390f9633f83e48f3f14243cf86830629205e43a887914651f8e3f18b34883310645e047c58f8a39da405c7c51ce90e461c88b608f7f1efc5b847fb83de29840f947f99ad20d3c6b547f799361bfc64e47f59b76218c6de47f199361c0c64e46938516237408d41b58d2606d418a87ef800a0c4a3f6ccdb051633623f4cca91956326c64e8c8f14fa321a374c6e9143d03d650d80f714a603d23f2c8c111760b7c18f44918922288a2f9c327148a0c8a2dbc48b08c914b64dc89b3146511962328a8708b910ce51182dd07d61e52216c85f10b628ca07fca1b01fe291407d4403830e098c12b43ad891e05fc234428b851628721d0c26b04a10e6e0ec81d7060d0e262f98a26870f184c339437b830e09421b3c6030e650cfe19f8a2286c30cac296435f9012201418640e79ad20d7c6b5400b86ce1f941b0837b072a2fe41c3842d0806002c1c4839b07422f645ed83ad08662e345c58bcb17922d745af80e70b6e286a219cb6516f210cc5c58bc916da040c50e4433970e2dd45c28b9b175e2ee45e1440388062e542198173175510b62198173085a2ebc5e2800b17b51f961b28c2286cf30d461987e506ce30923f2c39517ea115c23c844b86ca30821cac44b0fca10645e28395085a2ec23f2cbd708322ee45e04419872a2eb45d583ad072f0df45c8439586fa100c5cb437d88321f943f48395072e1f8c1be47e987222d8a3f2c7bf16e51f8e50e8b3100c62cca3f0cce7000e33a23efcd23000a34923eecd31022a34ca3edcded11ba37aa3e3ce4712fa39223e2ce73099239c23e1ce9306ba3a52218ce9b00123a72216c403173610c43df839b16ed100e21687c30722100a3e1c7bf16e90e465ae8391143602345af420d841a287a11fcc9b047e32723dfcb6d01362dba3decbc9179617742eb83148ac3287c309875d0ac11ec629985c88f5f289c4d589ad103a16623d6c79110711eae29c86528f53182433c47a785a60b3449447a58ae61b623d1c80d0ada158a373c61501361b9c10645438a860c323d0c92f159a24c23cfc673053619da10ac215143d0fd624483f4896312c451347959446132c18980590ab91e3e02e8338899326fc2648a268f0f26ec47589ac8f0711b423b8a308eff11ec0c1845e8b9f173c50d477d8a0a0c4c02081008ef706ec03b40cb818e032c1834779883a106c183477794460cfc1a18a4714391dd63f687f706290bce3c988bb100e26ec418411585e6288a089c005022a044c16c4771906a2b3441b476f89960c823b6c25104b629fc39c458990ae1624426476b8436084a3b4c20d042201e43b1c21d06251d862ec85db14651d4e4b1895f12ba258418a85d30baa28ca3a4ce2d12ca38ba39ec8af155a22c239bc68f14651cce0f68a4903e11ca62328a8908bd018e0318a228e4f287c25584a504191c8e2ef85e114651a6e2b685c88d331a6c34c8a328abf207c2af471b8d661ac438cc7b506191c5e40e87b511511c56439886d06291c164b3896914650cf619e8a228e03313c63246f39936088464e412182422872372c4110912117236bc9870d751b4e0ff8295061915f6203857c8da3215c55488548d9f169c40f88ae8d9b1e6c18646cb8aca15a2360c6330cd317dc2f746618cc219a43264555840a155235dc45d151e11821f6c48f07d91a5672d83591cb919c653c82508cdf17dc1864123943a0a0c0914589846a1622333c79b129d19960918a1c8b271d142c94663862a1e3441c465f8ec60f2a08eca1d14a2047232dc9a7158e26b204dc09b1439189e6c68da28c4b37dc1a98df88c3739f430d4623951612ca310c6f3143d187e20384ae8c3b288c247833c8b47168c743461b8b463a1230cc95f12ba28ca30bc62b0c1e1542305c9f5142118164ea89cf146517ce25a8a77095917c632c86650c9917b61298a75049d0a7e326829f0c9517ae5118489067d16762ce8a1e8bd317f418a45e79446123c19f45e58aca0c322f1c6a70bdd166e4f0859a8aab275c29d855504be0c522e8c5ad13f222b22e6c62d0eb216fe340867a8b6b1a043428a328b5f21bc51945a39d020d6c74145a18c26253a2cfc6bf0d7a0c322cec9d90b37184c3744595903216522ccc6b90d6e0c32050c5a70b91006600c80a08b2f07441274595902e0c322c9c757038a09422c8c673157619d22c6c27f0629162e3258abb0c9115f651381bd0af9162617a8314844f326c1138c9c8aaf286c3a285568aff1e4c4dd892a8afb13142594569903e1ae42d385628ac3287c35a89d90dd1157e40e830c8abb288c1a08a8506790d061a08a2289f30d6c27c409b8136162450f455986b60eac27c4557943623142d685c885c30b8416d83068a1b0b9c2864555909a0b444294553943e276c374455186761ab42fa85ee8a9f27044d2454d943e058410a454b9436099403f80fa8a931a5434c85108a8f09940e282548a87183c339453b90aa2b3c429452b93ae200442645298c56142a293ca2713562b644d3452591ee23e4186452383ae0654127452193ae289a28fc5cd1435147620884e30959146e46c88db1465139627289e7143d144642e85108a3322f445a8a328a2f) (ReplayFast.packedGroup 6 0x18cc33449cd8f26238a4e4c93105d224aa4dfc8ed11de0c324dcc96112c60c522bdc57b1435033617280cd120d26de22f8a6d08cd2086204882093670abc15449ad944e131c0e584b0856701fc07b41ab85660aa20d4c1a903560c4a483c03b032621d2479c8f311ea0c32472c2c90596253a471c8bb1061238623983ff07e9237e7088e22892f381c6f1849691bb36fc6e848d79b2e36c246acd971b55233e6b78d84878f0f1c6ac48cb9a8a35623f0cd451abd1f763f087dc918f328465a48b7994232ea3efc45b19151f1e63a8c8a8f8b31d4648444d889a31920dac1b518811f0e6148c408f7706d461d4767985230ea243c44f11ca36b2227c44f11c63662227c40111c2361a200c40111ba35c2200c3c70fbe356a1e3c3c70802113c2438d0a878f0f1c6a344018d96100446b8ccc8d971b0446a8cb68d8317e44678ca28bf3116c4658c8c88b7116c4638c7688b7113445b8c66889b0e6422d8c50873306d42268c3c86cb0cb400984f1073106d621a8365185500be007800d06560174170802e835f1a340d781b48bc718dc477833b0c1e17e42f1458f865a160436544eb867623d435e86c0892b237c3dd43f394021d9a148ca010b1d0566148815887630fcc1d84051892a0142051c4eb0145024e275809286fb0df448343a786fa2ef41d387c717a110d61be84350f862efa34ac6950f89239e47387c491f71a5447d49ab91ce23ea4d4ce291c71269e7158e36934b38a471b49a39c1a38724d0ce0d1c3526366ed849a931736dc6e649899b72372a4c0cdb71b9525fe6c68da492f735946bd49739ace35ea4b7cd671af925a623a8d50878733041e1496799860f0a4a5cc99195924ee64b8cac92473264657492198da320248acc6f1905002e0058c5c9223002c62d4907977a10d21bec90706fa2e4a483cb8f175110c6745843088f33a2421844579d163a3a225ce891d1d0e561ca8c4487f70e54621400b872a002c623439787f630b21cac907089611e422b8397072a2fda483c3fb186124061fd8c2e88633a3421845a39cfe168a3e2ce6f0f8923ee73687c4901739ac40548e99cd2202a34ace450d29239e72186948fc739043f147db9c7e1f8a3dfce3d0f7d126e6f4849a8933379c24c46259bca18943ed8df08c4b18946fe48e59b2a238e6c188e19ada23766ab87df878e350a23acd1108e911be687846e88a3343422847dd9a12113a1e3c4870fba1f7c68383c71a311f7e3ef8d268fbb1f7469a43c399aa0f0a21eccd308791fb6668843c880b333c20247e199961002243c8d7090e1f8466487ed19b91f863f08cea91af32cc46acc9f119f3224465cc73118f318c45bcc4d08b730e4226c365184d10d65e783a686cb1f1c1b2845b089a2fbc5e6843486cb0d9460d47c797761f0e5c78ba487232c8c1c8449f96420e42218c49f08621f0c74c443188623a8224fc49f0f8e1f0c74b47c788623a7a34ac6951cb21f1c72746958d2a398a3f1c7e31cae1f1c72647e38d2a39823dfc7bf1caa1f1c72547bf8d2a397a24dc49b0fb637d224dc6251c01126624c87db1be512663128dfe892f125c3ed8dee892f18946fd447588ea125c1e38d20892f1f7c69744758fba34f2237c46f08ea0f1c68f44758fbe34b2237c7dd1a751146228846f078e3472237c7df1a5511463ee8d38889f113c22883c71a3511463ef8d28889f1f7469b43c38786113c3f68ce4889f1f84679443d893610f43f68ce2887b1f846784405893210143f68ce0880b1f846774401892e10043f68cde88031f8467643fb87f611d41cb8bf308a10fee1b28c1e874f0e9c237844f087a2fc21d3c36518390e4620287bf072210041d383fb0fc515062a08047143522ce72884911ca51ec66f08ddf11810fc650e83f114451cde42f885b0e6e1442134c26504d21ec23b4c769143d01ce2308467032e01ca3bdc32d01321dea2b8c1870741158e19685710ac51ea633f87a880ef0cb403f80768f571a0c3d54887865a02f404c80769103017451147a3865a1e8a3c3c0db039a0a0c0ca825a8cd30cec334476b8f0e289a3b0ca1f02c21daa3a9c95d12be1d843a947b39436169434d4569865a15a2305c0090c151dce16f8a2287770a0c1dd476585161d921e8c00507a1142e19d850a8a530cec294451d8a3a289a1e6c5b10d520f322e5ca1b0b962a94287409f84a229ac12a40338066026c04f411d823a048230bc8f90c2d02ee1a280ba896712cc51344ad895a289a25ac4b5144d1bc63788a1e8ddb1bb450f46ef8dde287a375c6eb143d001e00387728f0300043c0435986b226321adc35b13d913fe00287b286bb0d7427f40fb81f6286a2e4c5c91435171e2e38a1a90f7172c50d43f981360fe243cc09b013d0aa600082a88ab7000c2ad435386a623a20a3c33b028d0ff61a983fc8c530d443144877865a01da07bc0f7143503e607c8a1a81fb03f450d4875865600ba16cc00505b101be001806e8bdf0cec2f7420f841e287a108c211143d084e1098a1e90e70d7450443438686288a438c339144521b64d38a2690d3002450848659346289a42ac9ad144d212e4d48a268a072694513411b8236287208cc119143912be2578a26888b0cb42b144198012140a1cbc44508322f4c0b98bd5143a2ee45de8ba7072e2e2c06e8b8c88332ee420c40c5971603145c64847836e))) (q (q (ReplayFast.packedGroup 6 0x201c45f88a886430c8c54183209633149458c41b388e61dba0d8c1b1036628c205ec0bd017e0c1a5acc3d314612d5e2d48e168e871d0c4ba88728e2f1c5c45487b70b3d2d5604582f296a711b43c18aa307a60f9c1fe4b518aea0c525a7c5b30b620c32471c08b011a238a5a6c09b10992d2e04d88509693276c4d74b47892212244eb8958968b0b7c5114b439306255a5a0c0610c392cfe46088a895a30fc45688a1c956f256455b8952967b016408e4b3b937623ac5994b398e8215e42e4457b906a0236046857a966f0cf41a084910f3a253a59ac6ab138226ba599c92d156224ca598c6b513b226ba597c4cb06851dbe16f876e965b01045244b2b8f1626ec41c4b298f361e02528ca1f042629441074b2780c22872592c14b164709c40f54b218b5a23144544b1f84ee07aa58ec0410625157e2af89ae8aaf286c29f8556963723ac58cc9d7135d010e1e5804302312c5e07b805301f11ebe51389d90f5d2c560f5808f03dd2ae615a8326954704a40958a30951718044be864a935b25f423082de8c3f289c261861e931b0a0c50e4901944e263420e89010ef1263651384c7096612d40e484f0920313c44d648e782e610d45578bb6863b0c745438324876723041f883b311611eee5518832893f127c61b8a1b15162e8c3dd88230e0122ce45988e68f631ec44c6449795721ec424b47bf91661efa312c7b10c491f7624f89008d8328f43ee4451947a11421c8c49f07221b0465d446f947a11ba4b4ca3d12d10fee24f83fa872f127c1cb41b58722127c0da4395893e0e52227c391147a127c2278daa878f0e4424f8a3d078d1f7e24f83910fbd17e624f83910bf1121e1c88a3d093e121a200c391093e28f42008d8496270e4424f87ba8d97127c1c886ca96230e4424f86c11969113624f839108990e6624f8391073110d624f8391086905ce24f839102e5116e24f839108b63242490c00b124124560058914935722cc4d5469591661a5247dc8b311f51f8e45987e28fb722cc3ed49a39572268a4d0cab9134112663d8849889371ec46ee849a961f2ae470445a99572382a0c7c5a50b520c320b4c169028d062e0c5818f060d05ae0b58212961b06540cb830696171bcc6544b058f5614e43418b0491cb1ac4359875d0c262394186863702f20e1a584c9d9151f26ec5474b078ca62c16558864c9607123c0c9845c954b22fc55244f785161d7450f81bd09ed2c0664d823d19392bfe1a6804106492bf651386b513b6219257dc9db15f31614428409f84ca027a57bca1f13b2184c3784af58c0618040f94af391d626e4498491191e624441864af183222bbe140825695db2184104885295d71e4418a4ae98a661d44325496b9c5a25ac7174ae78506030412a4ae58722127c1cc88230e012b8e45f85ab11512b8623d81871523117c548846095ab0d241a58a3095a3288c10e821b0f2a2b3626582c106852b2e045808d10612b263db88bb1151292650d80f9149203f255fc085043a07ca3d3c64f0d061e9c18a4ab38dd62afc374491193761e2c495400b893e24445648c37035a2acc0054ac987f6002a0d6c1ad18492ae670188f11c09127e5f5860317d90e461c88541093d2ace1cb8394949703041438a4a92db061c24484688eeb1dd42ae405780ae00d443a496b92da25ac18a4aaf979604b45e442d385a6255a3d3c2d70f4e1624494403980ba00e216bc2d7059a215a01cc03910e92a962bc883095472a9441c4aa183220a1c2f64a9f92f218042c54a9b85860aa254cc03d10e907860fc81e10b8d0b4e169894e952f12e425b4a958cfe181c33e4a8f91d621b21aac355062528e61408a38874f19fc18a437d99361c1c64e417386fa05cc1d34a8d808e14fc07b4a8b893e011c1c84a899ae62a166a48d5c8d2f312434b8c4a87ef1d441fb4a819c5a25b4717402b81f600ac07b41ad989206b462547378e6e0d4c5194a7f8c12255c151867a94f3384c7104a778e160c5253ac799062929b622584788dfb0e1c30986fc945b168c4058a2c94d731c463c42a1943e181c33d82a10c41299e50f86070de20a8433d4a6399361c2c64e4a61846a081441a4a5f8526096441a4a5b9072097c4184a57885a215a529c1c103860c1a526c0970175292e135817d04a51a36624868d1895291642b8235109924d63c989348dfb068433d46f78dee1bf2521c5ef0619290650e828702311bf637e8a3283f736cc6e341a383f6068c33e4a3f85da281a51ecd030f2e341251dc287147306441274a378912119a162c2c5055128d6141859683b7192c0ed8650945f2abc3264a2d8896186c23c4a2b8c021922514c6fb06292896315862f0619288663c8c8e943315bc2224a178916282250ac56b088914c62988360854b287c30386f90de10a76152829d0de1198e28985110aee198a509c511062a1e3441b4a11944e0714507c4c7095d283650d88cd0a7e282e50d85790ea21722504c19108b9281e0c88a05891e117213cc26104f20952500c74513d52326300897d126122e645c88c90c3127f61078a63042127c6186863706c127b639f89eb8c5a1ce24f4c49108c1279e478863a8c7326ec51384c9037a12c229ac53506c118de31c8637061918ee31d845e93bf060c18349d594361d4c4dc85390b9518ce31a86330619001e13f8293000d274629b8360939f) (ReplayFast.packedGroup 6 0x31bc46f4c7794360d145c181ef0c0602342e484f50ee21d3c1d3842d12e20e4a63ac9bb102a2c6a639c179115d2fd642e8bf498df387c4708e0e985330a40428265175608f450e80c104aa0a2c57b4c678c5e0d1425284ab0c02158c2338a3709222e4462e85450a1231941458ab50c2a084c024872698bb2da44dc860914ea25625c8c683074e26e43cc89588ac718bc23e847316da1a0c297864e8247129425084ab102a00045c88c670ac60c3431581229723129425580010b3231725bac47b030e1ca22b1ca1d17222fb45ba858716e2286c0298563018203fa5c8ca1d143e025c5c84c678c2a184c50f8a1d012e0a0c1064069894a12ac0008c67133e31bc3ab85a70b560c34034860d0c56048a637c757143a286c1328c2c98cf1294255800118ce080c63786b718b931be3ab830d143a16ac50d82651859319e4dd8815163531962338a3709220b4c1d3867898c704fc0a1862b0bee183447941238cd20c32034ca1d143e025c141812300d2084262eca1f18b22872334c8f50cd1315e4fc89bb102a315c62dca1f094a12ac50e8c59812e2e4262bc6b51635314605680af18a1179e51184cb0bcd2cc64fc8b3098a3281c5114c4f843e08645184c4d812e2e6a61ec0c11879311e2808c3b135d311630a82129887287c10d816314a1291e5118343148e0cfa516ce310fb61efc5164c41977205ca61ec2830a8d30ee35686af061930e61458254986b17ec37c8c338cfe18a2516c695145930c6145875d0a8d30be50d8265185b286c0928b9896b30f7c5ac4c2b8c2217ba614c21d010a2eaa4d1ccc704ee33121cac9a3072a29c461f4395872a315a538cc49189629c461b48f391e6290a613c6010f26308e4948c2195b624aa60fc963137230762ba85129837098c06d8187108d30660fb8314982f124422e4c1584060a5c1864a73837210540b441e994e607a2609c4910912255a58bca1b04ca2c5a281ca2711d6140a608c7b70a61303e51384f1141d28de2088a368073062401c4c0d94360f5c02280f48afb15f45134c0b944601841f58870981315b42224ad3909a2b4c4274c0786261d8c0448c0580a6019c01f80ba9807033c13586718ce2094a600cb9517ff1fd46e14bfd84ca032c12845af90ce16ba5fdc67f17f317f4328406380c628725fbc08b03d52fd63c887ba97e7144418a879910ad2bae13280cf04a1293e4dd89b915e62cec2fe8aea83e707c452781f29297201c4a540e581b62a82051c0a301c92fc664d823919392b1626a835c94fb094452c8256929726ec28149239296248c64d8c9d1926321c53e8c84947b21ec12285c8934309940e2825a90ab07445734503944e140c56288548f6327e412845a98f6216a224dc49b0b51114624d89a0880b101422843fb87f6315a4d1c39518b116a62d489a28c4b16a470c44758c4a36fc6ea446f88de28f423a8d5297df11bc6a74b0f88de3532312c625161d12666ec8498978f037450e475781ba287213bc2770eae286a59bc0dd1439261e2ae8b368673288c4ab8953130e1e7419c4717958e1c5a526c02314992cd64038b349613106c5e3440f9002103a545c47b151500e605f8038951f2a3c5134a9b9612289a464c4731191241e173890686cb00341b2441785d62a6a16dc41705b5160635185670b021112396c1c70c621cb412747c38fba1f0a5f6c56d0ad3161c2b4411f943a025c08f4b718d462dc25f5c28b05062ace5598a1e97d30a0c50f4be793ae21525d7c2df0f060d745d74be58a7e25e42c54be39382212a5f0c9db10952f7e2098415060d2f763ae86370e712f6e242848d17752f665138779095d2cd64fc8b3497af1e0c2304bd58ef20aa25e9c9bb144d2f462d68bcf8eba1ad45004bcd944e20044eb8a8e978f289c4788bc593ae149a5e1c50d178311cc22f4a9b88262a6a5dfcdd7093113ee27d830d0592215a5dec05f10e91206240835c9777099c12e8a30976b036c5da40fd943600ec07e4bb5818203742678a1a835706ac1834bb392c21e644a94bb185a60c525d7cad5064d2eb60fb819f0cf92eae0e28ba8881f27042074ba984ca07ba207c6a516911036206840f060d2dc62b78b70974f0fac1dc44cf917e133a5d2c0d301ae0c1a5cfc7b113412e7645f88ac9737287408f8a470cc900fe01f804903dd2e6650d808501fd2e5e6e18b95961e374c3124b93826228724fec9fd143d019e033806b03dd014e029806903dd2e46011801b143e0a0c3b44b8f9436147c54e85ce874f1a0c1d34b898d661ac418642a385460c52590cbcb179204c450e48dd938a21ca24bc8dd092d1c6659085d78f6e1c62096c12d0bae286a377c6ef156a1bb25c3c5a70ad61a8c5b84b858a7e1d5c3254b8383d601940f84b81943e32143fb8b7f991e3292473ca1b1746239a5bec8b11556229a5bdc9c1154929362828a4c8ec7086c3b14b5395aa2d4a5bcc67f0c0e19ea5bbce7b09ca39e22cdc59b143d2dd65b8856d04ca286a2a9ca1f0b0e1ae42a94b73901e204c1864b719026161c2224b6f993632743f8870d14650b6e1b782af05b62a6a5b6c9bd15e52d8e0cb800d05ce00ec5b147e999561fa46428c8e96d7095c52a824e96d323ac4dc895696cf275c3b54b6581ae21d25b1c307019621d25b0c62f16bf14cc1b04b5d86fa298c18a4b5b9436231429f887a9507)) (q (ReplayFast.packedGroup 6 0x24365288a1c8f4f0fc44388a1d08a6099453e452b8c2623ac3d089d713762e440ad86830f4e067429786790b3224dc47985870a551f963f28467092228dc47589d713762cd45168aed16a22e4462e887f18511f96576846711d6275c4dd86131826257c4ae8b3116a22ea42888b91011a236c3b888330fca146448680470d02193a614c5770a252e462888bf30b0a14ea5a8c46709221bf41458b438a8e2c660608a1c95db294450e4a2d881e294450e499583e207b413b808d0b9120f64eb8351137623ac4ca82770ea21d543a78b150c32023441e8ab6932b2c1460e8c5c907b20f43b848f99376307452747c9895620541b7862f0f9121e631887288f93286c45f80010c5a18ac318830d14fa169c2b682770ee22e3c2e481d30a211b9e5c7887b011a09dc58a420f8436026c10746cf8d06151433c86150c262874528821b143d19b65a18a328a1715e42e340b788be29f423e82770c9900fe51184ab002e004428b881506de02a405680af000200fc26585eb067e0d0424883f113ae031447c8a23007e132c05480ad0bd60cfc1a080c500320fc42488c51094212ac00b80110a2e20541b780a7015e00042298631016e17cc285815f16ea265a285c50b07ca2874145866d0d9e275c4fc859f10f220aa367c0c10a8d142e45d89d717e614444298a61040a264441b87c9116102de62880af015a02a4511803f09960cfc22986310bd60d04062801907e2124425284a10956005c0088517102a0dbc0538001002a286c45f85d116ea02dc50d8555137622fc4eb869302ce18245b440b786460c9c2a080b7137626540018683033e012c50e804f00a2024c1f1809107c204bc367899f0dce0a2c026856d0af20c340f586030a151b9e37e867b143e183c14186e7061a169c3d146cf917e22b45da85a704aa0c3414586ce932b22fc4eb869302ce18245b448f988be23ac23e847b137610f410e8a1b114e22fc186862b0c1e17dc4ab83930d06307a10ec21d143921e65a785b111f2142c58c891312ad1b3e307867a8aab155450e828b05061bf450f4555943614fc45f85d1033e01342b6830d0bee142c3d5899f0b7620aa026cb8f0b8e1d5c4ca401993ae0fc42488c51094212ac00b80110a2e20541b780a7015a02bc000863d08a618c400c86310be6061c3d489968033286c45f8b750f5200644dd86930d0619e4307830d0d9e15b4516401986de005c0088517102a31441f889d7143622fc2e885550f52129425580a7015a0c8c193854115da02dc2a08a1b117e004400a80030d06012c33c804d00a21854309801907c6083443c83e1022204bc12a4aed97e61a4c50e8aed0aea26442e38bb5132928b63e48830932f22ec4eb89bb11d625e41798793011a20e44308511172214f4327864d0c02180c58f463d8922314425580170022145c40a836f015a02bc000845f11d611ec4dd843d0c7a18ac18688a716d60a2c2c88613143e0a0c50e48a7943622fc2d384cf0ada267c4f789f5088a1dc45c788430ea62d1a31ec55516d6286c45f89968aab0a2c1c38a1f0506287221ec9f90b3e2c6a10ec26514f903164d189d707e2288c2488e1f0ff235546288c371c7612ac62f80170022145c40a8d8116ee0dbc3fa8da71b22373c05680af002a03144eb83f10922314425284ab002e004428b881506de029c05680af002a18f4229821d143622fc2d585d1099e22bc4c8899b0f6e05e40ba8b7506461ea4349815b02ca000c632879f00961854309828b009a048c1068019022221e2062c45f11d62f0c23e847b1c1e30944dd8749104618bc1cb83fb187e31ac629891518d231fc4918555117e22ec50d8ba31a8203140bb8179114e28744fc8a7d14aa099412840c58f522d442888c5d10a62bb450e8bb90b0a082c5e580c5093e321c64e8c7b1926323c3ef8ca5195222dc65f8967080a10f44b48bef1a9225ec6b08d5d0c4e35dc6b989811b1636245cf8d9f1b3626946d98daf1b8e370c5df8b9516ae384c7128e211c6628b22aac55502ee31ca2aac62f1376275c3d4899714362d44289855518b92d46317815b02ca1a0c297879f0c9a0a2c5b589f90e262c6a4cbc7a91376275c5fa85d10d26056c582879f04ee0a2c12b499584ee0952349c5130aea2fca091c7a917ea10d40ad8123160910d65a88512843b17cc45d87b7115e1cf43ab817700d22872091c79f04ee30e2034c547187a0a2c1c38a1e807f288c62884a1095602b4057806916ea048c475821d132e267c633843518a218bc1b789bb068a128425580170022145c40a80a9015a2a0c267853317ea28740bc83f1074e21c4583849104ee19dc029803f0d2510d650d826500a62e640608a1c843b02b400b80110a2e0dbc40a84ab0942314462b8069015e288c5ba812311d618bc5c68cb113760d143fa8d911b9e31d44ca89ef13ea319c6148a1b174222fc2998bf5074e2c1c13b8c77043a2c046388a2316ea208c6128b21186e317c6c08b771b4e268c51187f91aaa0fec6358397187e314c6348c7f18f232543f48cbd0fda10d43b387010f8a329465c840517de35846bb8d8b1b3e36cc6e38bbf190a1f1c46386c11a9635746b98d891b3636bc6e18b950c4a245449183c308de25ec3138981093638ec3a489a717720f1c46788d5092e38547138e330fb61a542d18a6d0c36202c3df8e311c42) (ReplayFast.packedGroup 6 0x24a2062c1db0546194205bc5bb0b722c1a057c4c106b9029e1d38392814720a44138928813b20a4413892a8127253c56d8950812321841028852811f35a46b580e706a901e64dd8b1a80d328dc53486e480a7014432740498cfa19ec031849110e100fe1458552806705940b68a1280131cec3a38a32800f0dbc4dd8007143622fc5118815015a02bc0008b75001218ac318862f08ba1b9418684910ada275c475883510c2287462e815f0f9100261b7881518a2001c50d88bf13762fd403c803f0012018c25084ab015a02bc0198491130a260c233847d08e626ec28483930bfa180c47c8b0504ee0a9c3aa81eb085a15ea019c36f102a286c4dd8bf5117e018c62884a509561ea403485090cf20a2c30a86130e4e2bb4024836f1376005c0088517143622fc0318c510956205400080150a120a2c3938033137627e421e874500a62b8a019c1230eae043c07180a3006501e633f80698d0630741d3405382ea2c1a028c6810d0a146a01fc36f102a02bc25284ab0a02001c50d88bf0af220d443084f50012018c51180ad000200fc51b86e508fa11ec3188050807f275c4758b750ea20e9c300861700a618c4317845d007e18f2029c8eb13ae0e4c582897d09de3172028c3a70c020e4a026c053173100660428100800f00240318a2318a202b4057800702be059c026846710f212443d44007944602bc5ba89bb06de205400c80ad014e001c5118009015e119c19985f3094212ac51b8491132d013623e8473149d012e2d98ac8800f006440a8001000e04fc3078669087a1664028400788e61d244758e0f08fa001c638801918a2208c612804b0012018c51187f91aaa1284255881506de02a405680790d06293c1a284cb011e12442448e1f132e3504034804d070d023e5238a1c80f323ac00c804b13ae00240318a2318a2005c0088517102a029c05680010a12013402889f9169e10f44d78c5b15921c4c2658b07008e05d459f832480d3268c6288c3707f612ac62f8c6b122a0e5c61f8c5318d231fc4918c79192a1fa44b38e3b002e004428b88151b022ddc1b787f51b4e36446e78001143e321c3798c8f194a32fc3f6846f12f6189c4c08b9f134a2c3c6b08d771b16367c6d98dc7177e2d5c7128e330fb61a542d18a6d0c36202c3df8e311c42384c5ca8dc31b5e366c6c48d731aba35242028cb9116e32c43e38b4f0e022e34620876680a3287c61e8a1c809b0a2c5988b42800f00644eb80091446129425084ab102a0dbc05380ad015e0004280861700d2014450f88eb0c02184c0268b35081e232446d88d9007e27bc30c856318721d34340875b000e2bea034c467146e124419989970be5014625589d711d62cd41328ae71439013e2298342809b20544eb8b9102b63144309800900c6288c05680af000223ac5ba80190c02013a025c00918a2129425084ab102a0dbc05480ad015e0064026804a809f319423e84730a55013647589bb13ae2cd45988a1f04361ccc03a8aec809728741a8806301820994034854709220a2c0858467148e142423e847306120c1434180f9117e23e201fc30d1876311c2b7887f11261dc44208444803300240318c51095602b4057862d0c622aec60b8b6b051619d450e861317d1002662884a5094212ac40a836f014e02a405680af000200fc00480190c5a18c410e4019803223ac04789bb14462dd41a88b31009601e43998601009a23ac4dd8b310c26275c5118491091230a44a78c3916a22e42026c46708fa11cc3d3852a809726ec4758b3113ae023c5118b7506a2012c04e890d009a12446148b5118ba16143858a1d01820eec2a3404d9446119c438833f06920c141858265046208dc5d783ef1439012e47589bb0e66180451687e513de11f423988c90a56257c4ae851b0e9a1a043284019943e086c50f88eb13ae023c5118b7506a21ccc59a8aed0c2a058c5d9801907e21e9c4388a1d092203045738283132e03b41e540198c02287c47589d7143a2b9c14182770422026c42988610a220e9c0ed8b0712fa06746324009807e0d4451184a1095620541b780a9015a02bc00483f110e2287424884890f922dd446c88db143622fc41e400986de005c00885171446205405680af00020024318862b0c5e117418688eb114d00260578a2306de005c0088517143622fc40a85d116ea00fc1a88c51094a128425580a9015a000402680af14460dbc50d88bf102a2dd401f8351094a128425580a9015a0064198846708fa11dc4dd8bf5086a26ec29c8683160a193c13b87510eaa1d3c3018b1503e2023410d809d046201e411b87711062287c4eb88eb0c26112456a885b10be245c004866c803302bc511836f002e004428b8a1b117e20542e88b75007e008400e835118a2128425580a7015202b400080150bd60cfc24880c513ae00644dd8693033e06840ce8555143a0f9c05b845306460c9c025804f00a2024c1f1809107c204bc58a87510a150136438849113ae26ec34985390d061b3c07785a7061a183c33c867b033e0a2c2fb804d0b76194a077c683143614e445f88ad1416267c07786150c1e184c1868a1f041e1e8a077c679033e1b9a076c0ed01de0c7a61cc849143a2fac0608546985326ec4758b3108a60872486c4890891023e4dd8a2316ea0d44301808f00ea23ac3f2847d08e6243459887a70a55)))) (q (q (q (ReplayFast.packedGroup 6 0x330613b8b82997b0afc1544cbb813204623bdc0830ef528662c38a18987303545c9c0951871234646888dc925324a4277435f943a2e4c1af4cb9943e06f40ef82129567287c4f0875d156532de3ae869f0e7121a64ee8868996b329445b4c5198a2039a59ccda71b5d13fe28889b909fe0c52202c0050ec50e461c8840489872ce450d40438086132a25ac4c309e212d2659c9b912b132be0008cad8b4e16ac1864cab84c6071412b4ca38e021f12650c8c107ae1dc2280c9cb0a01327e2c2884917e5231e3ef86f3118d13fe3cc879109fd2ace3098ab2948335d45204c5199223292194c4cb06512a265448c5099332f2c09a8bc8992f132c2f9403d81ae00f260ecbc9026e307233ac1f7033e19d2648c7f7190d322e64584ee991b18947124c8b9016231a644cd41144635543fc8b8a96172c2c2e44c8381960e82640cd5d18d131de4d786f3194931d61a8831298e732f426b4c6d838a29f2635c4bd03e1314e6298a2c95730d1c55c4169829605a20d7c1af189531a66b98a4098cf1d9c3804c658392072c18342d9868e0b62630c27f107529760f68a5d03dd247e3808c7a923b247c48e883090171c043e3461b9016186a62fcd4b1ab931763e387c898b72e546a48dc31aba36bc62bcd7318a329046cd4a7f8dfa29fa4aac9b912a92e06533800516b926be63d8c851702323c4d74c479b5e2e5a620ccb9080930f63808c7b191d30e603d88769853289c61d82a6983b04e45184bb189a628c21a0c79d06811b2e36584ee94ff29fc5d84c119c5a25947174be38cfe17f4327490780b602fc483427595462e6a01dc03b005d02be13a83df015d211e0608265108d1fa62a28c10878f0f1c3f487f8975f136c5c6c4bd09652e2e46587e896f7067433c46a18d421a8c186422f993608bc64e40a5849e02941284ab5956a19da434c75f10d12dde0e3824e96a3121c3fa8496812f025c1894b49829a051a5a1c28301b6093a2f7c60d0bdd2d063d5831495f3218457c4b3f8d662b1a14dc9630bfa15bc14d8392966b036c51a438b8d0614e4326438187020e2c25a4b138ea624ca588c5ad146a287253dcc3714f52c2e0e9851e95db071c35a826304a12a266aa8a231a821fe45444ae5917e1722563c587181129ee52a8a7a957714442ba8770952f1854301814680f3200403c4a7b90461c0241ec791107929b65fa843494d7052c5394a67993608e464e4a5f8a8a0c32507c19f03ee19da4d1ca2706d6283a48bc4f514be0c5202ac4db152d00d601a80548b8f067c2e348e98f162a92370c6fd06291b7e37086df129d239e474861a8973289c25c84db0965037606e88e6893f037448b849e919f245c06e8ae48fd31fa4467439181ba245c1c8497f8fd225fa313c7e90c4d06d606e81b4889f1fa406e89171346113a1e3c0dd122e0f1a3efc0dd122e1f7a2fcc0dd122e17e2243c7e9122e03744d1848694ab037458946cb81ba245c365492981ba245c588444d81ba245c226439981ba0e620b9c0dd02e51c0648b870088b7245c06e845a9243245c490400b922e002c6368c828b4724a42d1461b9252186a520c7e91b1128e648b8c6a945b245c6344a298fd2362a02ac05510e912d651384b514f612ba509c3330239277e30489630add24ae06c851688031be4514403d807a00ba1afc0970235036601e80d9005d0a6648b87e901ba355420042958de632120ffc793052a0c341af81ff13990a5614a8299125526be6538c710f8d22de45b8404932f0534107463d8f2618f24b3ca27100e2f8a494ce7913c639ea3f4cd7f102a360237fcc950fd108f65a08a22845f1bfc1178a1e847308f411c8312922f317c0e38c60922b287c6438c93161521e647888788a1738846e1850a921b02143fd48f996ae3892453c16d02ca26e43cc8ab6909f05b40b289b8863f150418f48418a3220e241ec96112651fb61418ba504a91f960c489de8f93231c27741b3862601040d947a790422c3422f47a392c22cca17ac2cf05de2ada115cc9b04563272168c283030e09ac060825a837f0b4417a8ab6814706fc56380a28e9b214456b884e8e3711f42304713861a2dcc3c043f987f22142385ca23091e0b7c43846698ec60852174c66901bb2e2c5c680dd1439039e63d8c8f01cd0b3616682e9156d1b9e5878d608d9f130c203861f14f612d2360caa302391a9e04681ea8d3b1a9c354830c8d27132c1198ad48cdb05440f64669977205ca31ec8bb107117ae239840708cd17460c385bb88f611822dcc03d0a822c1a2bdc28b0e4a17b22b7c955159e255a2b1c2590ee115560c681930a2d153e0c481830a2d0ff62fe87a086f7098c0e2837a86c71e5c15d8b7a826704cc1b183fc8a6b16ac29a452b880a329465c450b972a384a280c8bf0af220ea202c9a3080913be4d186c089af268c3f644ab9346259a1e1c9a307850f1e4d183c68803268c20044a58502093a229c1c504ca29f2224c7b70e35103e4088b4887c7286c466853f0b910f8651389c1100221b21aac48f0d750a9e51388070a9d0a8e50e806114810a8651389f91022219210ecca90fd21fdc535420f89ae07aa0d0c4c9137a07aa097c4e509c62542091c47d08e61e82087c47b030e117a051caf114aa28e204ec0a315b60272077ca1f05422aa453340ed98921a7462540e78de63292071c47d08e6) (ReplayFast.packedGroup 6 0x13943b042c78e7e180432842378bfa258c3d041758322032c14089a0828b05d4325405f85be123c02f81911359017e4f989f7155a24bc47889f9144e101c3fe848f071a017c4468885028a1de4196823719fe287211bc9e10c22286c3a28ac30f4217f45c8853903ee172431a863309f60b1c2dd4145943a2784308832b120e336450d8145058e0b243a284fb10b22be45618bf3166614e441485c8846308dc118405f93f2289c02f88bf143633fc50e405f891e017c4fc8a27125e1ff44788cd70e7a0fc450e806110e21e7467f892f13f2289c3fe8cd90ef20cb4319848f071a2ab450d87451975334e2bb8cd299b30cac4838d0f143532ee0fb8d1295031e743bb4a3f8ffa270c42f863c92d713841f78418925f0b7c2478a0891372a0455d896a90eb23b466b482f86320c6c07a466f860a0c2407a4555917e29b20f4c38b17f60c5208cc27703d10336341864e80bf017c4fc8a2680bf0bb424789f313ee2ab4450888b113628fc4788407083a04642aa83b70a2e26b4195805f10ea335c2a080cd14361d1456187b30cde1e8208cca3f1136222c44a88a1155a27dc4f9848f023228fc20e841b05da24bc50e411994361d145618119032226b208cc40711e21e842fe848f05da0e3420e841b11e2335c50e806107d620bc66c8c271a2e287c1468cbb0232118404c8317005e1de268bca1b0e8a142c4f08d150c6607dc5f946538012194a34cc85f0d3134564f08af89a271d144f08d0f15f214cc14f84ff069e08f2681c47d08cd309e3ce8c0a980b0d3c19e483d939630122f4c9b9126220f42f44c2195aa1e0c19342a7944e1aac4fc82a6980b25e4613407b862601ec0f64be18ec6301418948f592f217dc47a857e963f289c35a8be08d33216c288853d0d3107a60f48b1e96cf289c4008b6681c73084071422384462b525b8c5b116e11a4e1ad8a328cc7198c28886928327064c6814d118e7e2c7a11bc23b046e0c4a234c77908d1085e0b0821696c710445b147db9c761f6a687c6110a160c320fbc5390b9607dc5834ac393aa1d4c2ba8b8e925f0f2466c46998d321932376c6eb0dda2b0c50f48598bfa258c49746cd8d9a2162602c085180934363e48c888b7720a4599438d82fe16ea19fc79d067d0e0e1c68383095d179e3ce85e682d7287c271816a9a1722ec2eb88ae96ff31e45bf8c40875b11ec1d640af88ee02ba684c7c31046314a67fc0c119fd313650e8125189934064be8466816b086c68040b1816202d45234d078c621172581c48f1606340c22e4d059c661f6c34a844b0c361efc7188e211c262e546e18da71b5d32ee50e8193031a0c1c4178cba9a0706341834d0182a21cca066c05f019933fe0c88287134133f62038466994b329426b4c51961e3142679c2e919e5259e51389f912cd33ee5df85a899f335dc4bf4cf78f921fdc41b4cf5906e1f7c3fb87c899e71f0c6294cf18f261f9a676c8eb19d933be2038bc2853b287c30986fd0dd20a7437841d78ae2075c0ec850c99db287c4ec86130b3a2bdc37e829d84160a720d7ca63160206ba65fccbf1b8d33ae26281c5095d1436286810e85a70b4c21a4c81944635543fc8c8099d31444348842c8f1b1ad443642d38f1a1eea14ec95705a60a7418a4ce794a62ff2672c26314a629f222bc2e5021d10c622b843099c718dc37e42a5943e1d7434f82a499c329ac4dc4c1d983a2f2a648c8b719220e4266fc4d708dd1c7631b871d0f6533766e1849886fb0df43de40c381862e9a601c1871805336e5f78d60910f371c5878c511b6507560ea8886854b287c30386f90549158e2b186ea971b18dc52144c189822e3266cc82f174d32ae4dc89bf12ad2cc64dd8b3094d715d4430883a8307060c5354a59830e0dec52c8caa99af1e2c5944cd58eae30b450e4cd38d3e100436c4cd18f3618da64fcc9f0125333e26489bb095d11e630982d28897112c23c4ccd8f32024a65fcc151b6531de04c821095532e94422468b8ada20c2310c9f91376103a152c62115520a92344c6890d1628ca353c4c90d4d2a4e54984ae98c70b745d34c5582e61d9a628cd61182b35dc51c4aef92c616220bec17d15dd2ebe263808b03dd2e3625e8aa296c713645c64a138662284a598c8eb166101be02c806e967f31c463c87c518ed2a9e6da8dc6906f31c42fc87c9052a24a2349caa7106d08c6349823115a916960b3815b0869142e2d28b3e835f06bc62441818a1638c20b4c18102d12d4e71689651c5d17fe2ff8628964f10b43684a29838a2baa0a4c1490d6e318a255c011001e2d8a237c4ab08dd0f0e1e1846e92d312ac4b445a3878625a222bc5a308ad112e2d1844a92ff28a44bf4b119452368251cca291b3d0fee1fd8a38872b0e5451c44d7997e135a516cc5514592b1e23b8b52887b204421e41b991e21ca20b4c1b902d129364018ac6939f2ebc513494b8eae2c42168c1d105a11b3e3678a26806705bc01948c794460fc4593833c8f73252c51346b18042293205fc1150f7100ee05f803a8a6b1edc29a46118d6223bc30889ce82ab180c0aa418598a226ba073c0e7135d05ee0bd8c14807b061401e44ef918e13ba25ac40d09691ace50f86b30b0e1d742cd4b3d943a049c59e4ccb8396332603f81ea8a6315142984cc780fe221a09ac059026a0f2a662c4c5095d330e6e38da71b65)) (q (ReplayFast.packedGroup 6 0x331e145875d04a533164f189db0c4532465b987889897287c2cd858513c2184c07786fd062a26e43cc895a853b287c4f0829c9893022c689461f944e0e6c30f407d80fa025443b494f8922253a60cc41d0a2d2b361768068906720cc3dd808d01ed2b065668312818b031418a431181b62e9a07ac31101e928564eb8a151582219231ac63513a12a4e5138a9309612e36125824303dd29be4df8b8c919b233429f897919e125d6319864a8afb278c4f0857d143d21ce2e58a3d18311d2e46689c512ea1d2c4394415882a11721e2c36b0789298e6628a26846b0a4c11a86ea93cb1bcc5318a1e863f0b7c18f43fb87f631241ca8397184a29bc62543af90c60eba274ca1f13ca13a2610cc9114452be616f8c20925f24bc1c8469785ba1a5a169c8cd05a511362268af887d304fc1f44b63889a335a310c6b50c411d860e587608f1323b43c44a1996c6289a401c80314312f9e2d68cd490d3261443445a582da1692311ca270c4612b2377c6ef143d196e32d8a2683ab0dc40ea435f87e20d7a08dc755023506ee0dd8cc680730bc401c450b9006142a50acbe7144d207e40f8a149a7b0d0c01488708f4726e418a8799156d15962b287a294d3117453484669a7711cc23344998932370c3fa4d398e8a2c7a54bc931152e255a579c977136a2bca69bc98306b134d623987a69a6723ac5f34d3185ae0c52697cbff093134b62fe83928c83270c4e28a328c7f18fc32085c895872b0c50d4d2b961a11720a5c6030296162a694c9d710ad2f0e08a8d1a95e71d5443949c988122f0a15fc2770e8a0952062c5fd15e501d64e480c480db288c036807509960afa033c0670ef9302e51182ed091e302a693c08903d934965298402864311ec1904d238a0a08a45514d218e8a18b45824b1f8c5a2fea4e4c601137a2722334c669143d2bf651389f910222c7c56e8afc9a3f26f4436418d831a10742324bd597aa0c1a0eac08103a91e3651389d90f193476265821901122972294c5f70a51346e23e845e96fb0fc41f5881116f934664118c52990718c422f44a9883610742548c8298cf30dc612882318cd345e41f86e497ef099426381c517ed344e0e284c716292a0654088508f131e245944d0f892217aa1beccf506fa1f22683ca270d4a27642934c919886324259fca2309120b0c438444f889e2cfa66cc3f1130d2cfe24b87f481f3286c020812701f106160c28b3e99af2be46204cbb811a022c2ab4665969a199215fca47067a016402e8313057e0c1a648c2df1921325615782c4992312243ca801f1819085e10d821698c328f41d34c2b8996261a2c6cb0b0b1930365118c4317af0c4c26582c1148d1ac61388bf682ff05840bf422d937a1d7a112c6b1044a08b4518475f90222c6a3acc7590ebe10b2420c42d10812ef630c89770a992d2e18382e103162ef2598cc79122a325410e4b238c2a184c1064b03943615e445f851e95f30ba43ee8c3f18a631ec22d81850721195629f89790ca90f161e280c28d531aa422249fd919a29aa4b6ca1b0aea318428f492f8bf23242494c4d7108e26ba46ecc8712512346478840710d9054e03f815290b328745dc8aaf14a920a650d88cd0f651e8e2c184448ca718b42da86528ec30034278808310ed0e860e386ab07411a4e51389d7054107760f181dd14f914b629686928e1709940db8ae68e03286c0458271181916ee5d18a1b143a2ee455788368a9b22f446e439185d21f7461f8c530ece1c0459f8c710bf20e4414a88b689f711ec4b644338036007400f843289cb2c3442344dd8a7a2c1a04ec2df013a017c5b3449d8ada0f8a0a9c15316450ff629f864c813b02742038a0687d3149461543ad87d2138440e40b3867a02cc438435f8f3a21c214fc7910f4508f623e8a4e813b027402f8b668327201c598416b8c4e260208dc97711a102761fe8a1f037a16ec50d874500be123c2d688bf143a018426e828d047a1c2c1a6834f068e1e743b1816b10520a7c478841b013a26b41c68631032607dc04c89b913fa08542728858813b23c450f8a1d051a01840de876310521ff450d88bf046e13fc29c85cb141617242ee835f011a046c189809b0ec213ec24e892f01390a7e1fe8a1f143a0a3402f85bb143616b445f84dd047a0d1c1a680610e161e741a787fd0e8a123c6838d01075a07dc2a68351046e0a7c265853306be18744df492f8c0607b230ec56d171d153650f81bd0ec6144427f834506261d842a684e516950ff650388f10b761ff450d88bf0b5a1d1402f848f143a018426e861d0e160d3c3ce8d15071a18b41fe48598c2a254a1feca1b091e07dc0c889b909fe26b41fe421f943e06f426d821f042113ee50f81bd091e13ea0d3c013002e069a34bc3c90a2e030a2ddccff143908c62eb88a884330d1c1a682308353319460741a7883a2c0a0bfc17f0352069a0bac5f70bad017e02f82de81db1a5c076831480bf123c02f81911359017e247838d02ea286c556874500be1cd40fb405f93f2289c497840702ea2ab447882370ffa017c50f8a1d051a01840de848f0a2216ec27f834f118e14ec5f9809b09ca08f44fe819107ce0fbc10f821917ad20a643085bb943622fc3fe8a1f037a123c1a28575171e082427dc53b07e2231c38584cb0f3a13ea0bac05f143e27e4513892f083a106c0ba44fb8e9a) (ReplayFast.packedGroup 6 0x1cbc38b4cc581822a8251ec8f108c9083e50d853f147900b6045820e805300a4016811c9037206c5134c9f8eae16b412745ef861a17d42f74c81898e290620884b6919729046aa88ca8927022c58a40c38792030a1f7c3ef092610625a6c1970dc928160c88a0495bf0c340008b0c90ef03545a68876957b2af43274967872a0ba43ee44c3943616b426142a7944e0a9c56f896698bb09dc39f82549457034c3bd444193c6275c31141639446111c22081630996291a306c19b02f214222a8c60d0aa1207623e847b0ea228aa383c7070442287a273c28309120fbc273881c80d30b7c0344437886e317226ac41109a931866aa8a2312f61fe262ec43b10e131664ae842c80ef294c03b4019824a0062338c1870ce11f963f28460986b0e6c2b84c07986e208c562497d966231ca40ac915043a324c4238c848c9b3184326455592fa0fd2256c4b30c4612b426488150aa90936612824c94f729ec3e34873917e21ca5f2c753156d2f3e681860118451c4e3cd8712893f2ee450e8a1b155e127a5c6c533160d25be4b78d551ac12d564f08ccd1af52b96030848f10e11d9e174876688c711ec2314ad79642326463a87bc958b30fc6294a8787d6288a30eca1b117e169c30e42a985c60aa2500c8f108222ada4f5c4911aa11a4e475869290731d744f548339072230441944f99462259427c4973811a2d5245ec18701b62bb460d8a1e916f2b9450d48b5892217423b9c7fd10711da66498ca88e9732645c047258c0e30d228eca7b18b9140651381d109a90f466a0830a871b27e454143858ef2281a126cc710de61b2a125c8bd116a16d2124c9f30e95090e16f85d08403123c16f838c82d30f545624103900e2e72036c24d15ae01b45118d7480db01b450d80c1143901b60368201143e35b456b824d04962cdc1218a1d01ae034c0818a270a3a13542718815096622fc2648a6d1a4205a468b8a22820709243fe81031a4218b43a2851114461ca423e83850bc62a2c28085330f161e4434e83d0870b0b7c1c08383144e28442638c0f070a344c0f58c070c06052c5f28d5e87a32a1c18642498ffa22fc0818d210c5a144453687710992272c4e189c5011a15d469f81eb062a13fc5f9860305ea014447e839282072dd451140d18f3206fc17a83d080db27e45c6806d15ae09342328489144501b64088ba1143601b406d8a1c80db30dc1fd8ad7166e1dcc0878823184a0e5c61f8c5318fe080448a8c8705d2319c07384d7143e002c491846f0e4a280435586f318e21f1c45b8bef14461fe44b98d551ac235dc4bf824d08ca123435e86bf13ae253c4758d6d1a421c5422f847708da38ec707824b0492090c6e787191a8235246408b1113122e7c5e78c89143a2ee406986cb17922c843de8c99183a040c08380050f321d8c3b480d100d92f3e70f8749134a383c6ce8db51b8e2efc5ab8e251a091c963928078971b030450e4a15942a289a2cfc59f0ac92a1e2b283148b5f316450f4201944616bc50e80c1143622fc3fe8d6d15ae09343948cc514462b5c1268729143a030450d8bcf0b5e272c12589bb15ae13242598a23143a030450d88bf0eba09346b587fd1ae635b42888771011a2e34100862d0e522a1c3728a0708ba12440778a1f0c26166c4f086fd193d33165368bcf88f634822d7ca230b5e122456b824d08c916be5e7824b15ae16bc6628d731ada09343098a230eba2b6c47686e91a8e161c23286e18922123c4a887990c6e1b825e7cad7049a2f3c2488464979f092c56b8cc5179e184c4ab4bcf943a030450d89610b5e2b5c6b98d6d0eba166c5118585062a2dd469045af8b5e28740608a1b166e27e45e745cd891217326b8c2ed0dc916be1258ad70b5e188c513824d0c2635c22e6c2ed08b916be50e824b15ae35cc6b6824d166e03045118d750eba184c50d8cc516ea11943168d210922280418a867b0b9a27cc4fb85850d0a1bd450885af0e122054028853a9af70c5420085850de935d63948a07150d35c64b087991ae204ba6b9ca2315ae09346ba89e11ae535d63fe873110ea2e2450e80c101b62b8c50d4d738d6a289c08a845d140e1b9424888e49adb35b450d80c1143935c624884649adf14fc32444d5944e138c311448189aa120265ec2c3148d0aae1558cbc9adb288c56b824d0e5211f423d8d389ad7289c4fc8b669ad326e42b74c91861a175c64843a39b760e8c6de4d678bfa19526a6c3471a9935962098ba495af2b5c513841d08362e9450e4ad793f2287406b80d30ef22d9a455c8ab15ae22a26adc48f13591f7e3ef86f3116d301e1a3834d180d253e4a780d31439253e4a78a1d01ae20824a7cd5b14460b7a10ac603072501b60f882150c2a253c0364d5f8a820c92469c32711a60c8c2a085f310f5356e1268bc09ab314fc32542ad855a32f26abcc170cf5354e2488a68953f1cfc54f4d518c6211722f7ca250bdd25d630089749a9f09b412d435585be0d526a6c2b506492af655e86489533008c0128a2305be132c1608489148d06260c482e71531351e378820b0dd135162238e1e99fb11cc67e40e392fa038a69bc53f153d0c4627983c1062118d609e85d70c691fce34183ad8a8a19e2142c285091a0eb2348c7f30d2234da6a1c83f140d34fe51389e313c212cc0e88a1e99af20fc22e4cd5902228521aec26d06b9))) (q (q (ReplayFast.packedGroup 6 0x58c24482df16221ff451384e31a0235444a18945128224fc3f980c90a22089442b83450b0a0fc46104225927e23c4475816309120b7c6808d51162203244a287f308ce289c27184b3084a132403584ff062a0b54611406b91e223ac05c8a1d09120b7c58887fd144e138c04d8945128224fc2fe84ad09fe2fcc50d834f07e22b4419e870b09ee01aa0b1ca2700d101ae031859080cb08442238a4702c60d2c1a4806500d60892129c85f0d1233a20b8c97904a503265f181710f5102e62838a231472250c4a28941127e23ac47882df144e071450c8a1f1446119c50b845d1aa206543a68ad3161e2f443fe886110ba0fc414583a7143a19e40318b3f10e20cf45d284430192095433283ef01722eea587ca1f144602743ae862d0dfa2de443546e380da096a283cbef11d6289c58788f109c607443fe8507144628e44a2893f11da0a2c3718403162228743858a1b135e26fc51287f30a660b7c6808be309592fbe4788507144628e44a18941127e2c4416f8bd19aa22de437e886a9623285c16f4ac189e22b02587c5071446250c4a0893f013a1d743168b790dfa21aa283c8eb144628e44a18945128224fc47882df144e07442718a171aa21d34569885d10c20fc450e83a7050619e40318b3f10e234ac223850690df1a0c5bd8b06902f205c1d3486b8a221d323c7ca23107e1e3c183435b86b621bc43583149583138c0de8c80953f1d4469b4a4b8ece202a129c53704a528e62448a22938f1c1c31449af8b4e30224bfcc85101525f62fe8c3292eb287c64386f3191e32920b9c17318a628b45388c5492df324c6034967984a208c679492f9046247a0e6c921039924a63e287c7124624546b546e189121b820dacc930369233e6bc8a3890eb35e458848399af225fa40acbef12dd203e5f78d6290072c3c4b747ff961e358a26bcca709ad1f7e6538c4087f70fec63e47dd87f631fa005c3fb00150e561ca8c7c8f8f0e5463f47c5872a002a3e1c8cf0f891e3646787c68f13233c63d42e985d21f0a3bdc2e90fb905ce0b987c28edb11f42488466889b11343ef42dd85ba0c423a1cac1144517be35085ee8d27113449741f783ee286a338c9f917a11546315855081870b7406146359a66289a2e8c693144d127e4e3874288b7275c69f413f827e18d2207ccd5144d0fa635b83e881ab03543bd403581ae0b9c0cb8034843b1ffc43a41858d46200a02fc40f0e42127c02f8bb9184a0e5c1ca8c071ae605f46a0817318ce087463d8cdf030a34dc5d1845a80bf103c511805e893f127c20787310e6a1cac06e8a270ba20b7c51145d1821e1744478849118960b4450e449f8402288a207c40f01ba289c67f8a1c88b730dc612882308b5103e33880dd081e0ba43ee8395186e30fc68c8d73144e287424f821d19be0b444d74671881e2e8c17487dd072a30dc61f8d191ae630946338823043a31ec66f818508b728745dc8aaf08b5103e0be8d41081e14fc54f440f8b5a03745138741143a0b4450f869f10710f0e3da880f0f110e86475878c84a71cfc4ba41cf91d6341a06ec0dd14390736491897c81cf09ac33840dd81ba039c478819108ca123c51140e781ce30dc1fd80dd11e2030413581870742094c316873f13f22ee40b987dd180e35cc63f881508de24a424f85ad17a21db450f81cd039e1432129c3c3180e1f745dc817281cf30dc1fd8823155e30941cb8c071ae60f0c4fc8bb902e6319c10e8c7b08de135c0738185190e35d422d40dd82fa350420783c312ce03040c882871496094c61282771a1234dc06e4967980e32a43ee43c392ce32c46b98c7f078631cc3858d80881f26f435589f9081e2ee40b987dd072a287c6438d77108e061c0c88c0718ce31fc48a80e719bd35ae63983c292fb25f41e14ca9977205ca649c1730fb9087663f8c7b0dfd05f650e8d6b02fa0e5c1ca8c9302fa0e5c1ca800b195235f410e817d072e0e545dc81731a1235cc63f89690dfe31ec67f8c66995331c463e892312d22cc41748d089927287c6438d770de625a46548c9318fa31fc6388d7f19fe301a6c0ca1f190a1fdc3b44d7f944e1aac4fc822c9afb35ac51389f90e7e1a7c41c8d5e843b35ac34f82a702fa0e5c1ca821d177205ca10ecd091ae625a410e82d1190935ee15b85f29ad705f41cb83951962168c6b98d6b1a1205cc3858bb682fb0ba43ee8395001605f46bd8a23040230926bdcc0718fe248c4b48915043a1bfc6428c7b1af627e45e8849e9af7289c61282d1143935de6438a1f00161bcc49d4d7597a22e8a6b9c00b18fe248a10ecc7f192608720bec2e90fba0e540058c251962168c6b5892318fe301c0db826b02f935b628281009ad7321450f800b1276248c3fb8c7118f923762fc88dc9ac323142d688aa8ef70db43bd47e588f61f923b0c0130ec1171e0ce85c69abf1cbc4fc807899ef2c1c0ce850889d7183c2754b25800e105a05ac1bd01692b965728a228393022c26381c88ccb0f2c1f886648393072459248dd99ee237268bc16702b62e420a9c015001a31940a945198a32146c39e47ef964232643f787bc97ff235c5ff4d058046006c1328763010a06dc3fd4c4d943a03041418c4c967b289c4dbc4f1142118ee4db84670c76124437e464b943a030459e44d5808e011432540fd89aa289a043ca1b017a141404380fc8e2f) (ReplayFast.packedGroup 6 0x8ec1d480ba87332f5c511420d98e230941748c79073208321aac19106a90836638882304191aee24781910d750efe64d8c9d0fe22d7438683be8bc3202c2f0470598e22ee40b98c79191e28745d087050a561f7c0028a6719321e32382c17318f22e8450d8c8f0a561f7c04787048bc32ee450e8ba1143632d43a58390856f11cc16f82b7068e0c9a2efcbcb17921ef42ef85e098fb018c33e480d943e2ee450e8c8514f6355437381af101900a650e805900520cf2406cc7d10191aee41f86ba835f31c451d8c79190a323c0d78a1e8e1316ac2d387091917322c1864ca98ce2321a653c62d0c6217b2384c5ab194d04d650f823515f503560db80d5161a2d0a08fc11f026a0c4a2dac7090b6904c6176837506e634aa08fca1d0262047a653c5a70a49328e5c5893e835f1f7c0d78a4a98fb352463e4c8b8f36168224eca1b0b4e127263ecd551aba31f2640c1b70506100a63fc26715a9295e28d8a569727036c5c94a4b986e292a63ecc69127d299650f8283036e008401185af14ca025a1becc7117421d9c405837d143521ce4398a1a95772aec18a41af98e22e8451d8c79190a323c61b81af143529ee6388ba1147631e4647877b072a2cc450d8ca509ae1d2c53d4163994a058c26b4a4b984a208c5254c7b971a0c3220ac1950829319e0cb80e10bd906be0d78a550a561d2e2ee874a85a714441694a4993de27d4519437d86fa059452444ed91d613b2625c36f06e22c32619c28b057d304670a8c4a8307098c0db828303062e9412a4b99835e208c6194b1d8e922d5a382c7bd0f19163e0a4858f061917862f08704949331c43e4874b11b906be6428c8f143e14ac0d7820c94771dec6034907944e276c400884a8987239c225447193b611c225fc4bf06b908a65248b99163906b60d682e8844708a411143a589922f620c0cc110fea06021c2c4c3144628740608a3b03b20a1c291883f120e0e121cfc95508950b6616c839f074a28c2629c8d508e906b60d68ac4886325542184c519b5e24fc62b41b582e606b40da4c4191ce112a4d3ce13188111d66e184748c4b18944d34c4b8c4a389a5abcb57134d31065ab8e26931736d46e4493b9b66262a491cdb31b912486490893a8f8b1f14491400b8016248a61fc921124526ae73289aa91f7399447d48e79cca239a51ece67135526be73388fa92ab399c4734445811a111240fc9f9144d021e00880868e2723c44aa44d18e260c32048c16701210bc60ad84d0835306a4513425390b6094a071c47301c505c62d3881e827b04f40b8405785e2015a3e1c809135d1e263c487c287d318c451e413f8b6604fa0a1c14307d127a631889e896232c44511478985d21e220dac1b518a5233e313898889a305b466944c394460272238c5871099062650d88bf098501d603a88c880b7016c0c443db88e213441ed835c91873504542487597462162419c8cf0f91127e4f9849e8447088c265480d9a92203443a45dd979617745e4408f993a1c1c64d4025804a008c04746a98036007404743a18742289a2c1cd0105c50e160ec8384893f230c24f45678b06159c35444db8a221e4441944b789b612da2c0cb730b010f8651389d707c116062c0830c9867328c5694c219196366a08bcc3f022d2f46333830c95b7321c56d8a1e880310045e84c0993961e2c5994281850201b412d4bff8d5627e41164bef92ea1fdc652417f82fe0c4a4bac91f12e92f463d28314976331a443a4b1199b62c421d5cdbb075636f25cac3e706791efe6a487be95b7247c56d4871923e328a276ca45196505660ac84ec8f7f203c438461b8ff231422dbc4110b6d03ce30d8e3b0f7d03c607880f30ff52556208895497270dac1e08c6296ff287c64386f319152c4660a87f8961f1bcc5bf4adb991e2b4e379852a94e32ffc5ca4a3989be136451844dd92f22fec1d384dd0629013e51182df0616013a1dbc3b71b9d28b66c08c7116611ffe6a487fe80d7018c035494583b22c323f0cd4b0fc1250e0ea8b0c8b4327642d0409182b60244289494181a6070c5c94097943e025c334493f8ff2288a047c08f144524d64118c55101519b610d866c919f208c4054871919e20366aa8d5c8a0f11cc28347a9868e35ea1e9c49108cd06c61e981b08d13061c131825a8ce720343454507868e0adc19141e194360c541d3853903c217742ad44f784ee1cfc1284057832e015a270c3ff09120b7c69d44ad899a2ec2223c20504b21bb2174c2e918a628b45388766884b036c143824e83cf07940f380f685ab278c2718958844b136c2708ad4841b328c29587df02c71bcc4bf411798a606b40b940c992f224d205cc98312e20d62032ca2300ca0b7a035c0610ce501960328a1f017201ac4a288f1142e24fc2448d5114d21fcc233847d0192019450f80b90b0a13fc1a787fd08ba06540cb8a1d11d6289c4a08bf3148e0fc422182c3067a0e6c5d28063095a164450d828b0eba099412a406b8b0e26fa032c8eb144e06f424488f105be119c6a888eb0172287451384e30136251449f84b3022e2c440b189bf0b0e01ac34186790cf6067c145861d07de0194106406b8172058c4df85830b0e23c4475848905be2c442338a2709c612cc21284c91a02354404d8945127e2b6c0358c230f220c541d383e50c520a2c110821082c723c447580b9143a)) (q (ReplayFast.packedGroup 6 0x4be1ee812f144a210c3e14189943a288c16f81e50312287c050c2230ffa02820f2c1c50ffa286c45f8579030e22d452c8d77106a16b4585412f850607143fe8a1b117e18b4318840b194e252c53e81d901ae282c0f289cb14da258c3bc86450b4a18240978a4f096535de50d8579021e2b84478840c8bff18244b1867f0bfd1cce0db81870e660bda371cba5005d100e13181870dc6100a6b2c9e90c5e322a2a8c551191520663cd82e08d43337435046af944e1abc40c886c875b056c1d383ac984305ac3df8c20995f3484582863117ad1c964b18724859b26e450d875105be26f447580751666334c1664c9589e23252614c8391089249e50d878b19c120d613b874114f917d63a484c283c3289c4eb88bd1ac906261418a1b117e1d442bc815b02ca14e40f08b0b03121d5c4a58523173618c40cb80990f560c1c2fa8cae8f03101c5e0439f8c4a0e7a36cc5d70fcd118e16f848908c5181648d890f0c9d0fde2bc8601123a0e4a17bc263030e29f215eca27100e286c45f89bb11d615e440287510f02185c3008223106a27d44f7830d195a1b6461d861d12e2149c1fb82f7057a18123c0ca2711d6286c402822318511a8622884c391f22d5c26146739742286c29586a917e21a82053c9bb0ada19cc48e84f5124e029a205c4730c62320c653878108162e926bac78b167520ce01288329a0f00943e4458d944e2704683858d0a49189e3138daf03f635ce5cf8b9719ba31064d38c408447286c45f82229ad71894261ca3d11f6130a620c74918811bde37b875b15ed2f763a08bdc9acf36bc6b349c9802e27226b3cb970936358a620c62518813596172847b144e061c400892f10d9358e64689a91276112c4738d4b8e9228f2620c93b147a310269bc7491c6110c66d7898b177e126c5cb8625191a10c2698c823123d1ece5888c15123e1b9c638883d1a8118ce50d87450a7207dc3d986329a5b23c44758a10993b06446ad8c9d140d30860fd8844980b286c0878c8316092eee47c8a3c80170fec00543ab8fba002a0d6c1ad0fb9045e08b87dc87470e8c1d58bba904f209c599404380860cf24bfc7c9101d247e43886a995a625fc3ef4025804a1aa4533486983f61fd224cc995167236bc24c48099046113a3f0c4911809171e46d886883c3057c2e381e08df31594186440d9396277c28942e1948a34c20ecc1d901a6093a0d5c40d05c213c40d542238b5634da0b0ca1f0996058411182128db3286c45f8ac30f411a8e3f08c208bf71fd448f458d943622fc2bc8809106a13d450d87510af21a8c2c685fb0df21b622c6ca1b117e169c2c6861c9a1322fc50d468f9aaa2a1203ac4671aa2340403a4431947a26bc21842538a221a3c1294cf9874e34b418a4c7d8a7e2f8a422cbbf093626944c4884508950e7e51e89af073d1f8e71887e298d3342450d48399b4e20e25ccc87102c524460b3816d117e2aea422c8f9090328f44aa43d598e22114106408794d22442010c021001e021a139c3d504e612020d6c77b035a28ea08bc96f1926045a34ace350d291f6e71a87da8fc738d43f148fb9c6623ea4d7ce33135d28f671987da9357385471048df9c26237a407cd4b101d262671d8a3c927738ec4d548b39c7622ca41cc8391275189e313893a930333e44c0491f9072262237fc91f0dfd232e4658d9c932b31a46ce492f91e2117a0d2c28b034a31f21e3c3c714450df61be8a1c908b24bc5cc4733836e211208fc11f143912d63998994805300a451142b7896a289a0d9c2b70365334e2448cd299bf1d1466f45e18bc2289a2bec9d70af905c63578170827b050409e492f836a24ba68ec5ab1a3935760ca8b0d174a1d8268ec5330cc22d8228ecc7116422c0428e41f1843234740a781f09a930dc45154b5f8b562d7a69bcd371435245e2a28b608d431fbc52a40a19396286c45f85790ea2180440286a10db21be448b8539160a028451248e98e8a2c1458f8a6c89f7104427d4805939620144744d3f8ea222fc69f4cd59a421d143168cd505a534fe2bc83dd0716144a532c01b14c90b6615a82d89a1b343446b4d3b857e2c1268fca270d4a347a483ca2713821a944834c0d8b5e303220bc2af082d34de2998a0a902f1a043428816836b06d451d49118c0235446808ae9122113ee16f84fa80b7035c02d4d338a82162a231cbdf08c533b62d58530859b0b3418a4bc5944e23ac5e248658922123c67640ef943e27846a38491091e1bf407789b90dc1212e513884b10c9346651389d711d626ec400865a95bb10541278d6508b9212e56e884a882f0da420b45958b2a0c32645c525191534262bc88b699e72fac12741cf944e26f40e7456b972e1fd20c5c2870316093a25dca1f0b0a1bec377446b890a11ac23344b7897612da050ca1b0ad6028259ccb39131529de3cd80928e0f1c1c53b4ce9891a118266fc67f0bfa18b432a4cd58cfe359a422c26300da2112669c49113bd32ce4128a1c993b23c42f44c9b93c628020bac979143614fc24e81750b1531fe20d841d18fd16562cc85950ac9323e6128823106d00fe512803f194d31fe5868bd698f317f42c54bd7974a28d2412c2770e8a29f23c6c06306711e062048bc08e972e9455045498a9210b2386c8250f01178635f881910c908ee3b38c7105d231e464785e08177097463f40898112) (ReplayFast.packedGroup 6 0xf2c3958bb9027a31546a089750dce30540fd8431108a315c7078a85089a12fc5d143cb8fea369c6c88a230ff2089c02f8d5512f605ac51387fd05e2028c61b8b75184a0e5c60387dd122a208c6e785430ffa288c16f8a27025e0744113847f097217ac1e58bc08a87383c41e8c211a8207ec60a86e70ece25d225fc8bf0af2247420642f185be180439f80a30c5a272c34f875d05e22de427a86e504821044163c06d0c021cfc31689cb16ea155416381db09aa12fa27ac61316ed107e300873f0c5a272c3ae82f10e4a136c20f8791179d136e18a83a719ed0f360b58cbf18410f2e2468485048e028c316894f15460f2c0ad81650d061e7c5cd867b0a8a026c04c860f079a2b7a1e5c0a30c5a0f94288824705be028c3168473129e2e6c509809b01320f3429d8b0d07e2000415883cb0be6018c09f8542825f089c27a873f1396287c30082f10c5a289c097841100da0a943fe8a2305be155437282c703b6135412084bf89b60e9a097ca27044e13d450f87f7190a028c61b8c25072e301c3ee87691b22017c6e78725127e288c16f8d5512f604bc65287f50fb235043738c15119e12fc7078c211b4e07ea25fc6130eba1a7c23984071a1e18ec5aa412f977204ba23fc3df08fe12fa30fcb4507a513d65138227143e1a7c0518b71090213ec5114481943e1d7430989e114460b7c5ba88b511e2024c668829c864f1614375406f824e01ba115cbe30629089e30f8d4102fa028c5138227083610741158327143e08bc5db896f186e045c48a80cb01ce208c6128c55190e04bc5f7880319622b6c3ff8411080e1d2470f8e0f1b9e288c3fc8da7185235545424327944e089c115841b083a0c9c1178a1c864f2874642861f1a8205f451187f90146289c113841b083a10442038d5512f61fdc3a48e1f0196383c6588dcf186e1ce46128397180e1f746c08c730dce369c6148bb90ae22a12117c94317ad08ae1158a27044e106c20e80cb143e039c20884071c1e187c6a08cb1014630dc612839710462b143ee89151b2205f463987491c3e373c3fa822f1b4e1c3a115c22b0e162872115ca230ff21fdc6c88a27044e104420387491c3e106c20e80cb1c1e187c6a0817d1b9e028c61b8c850fea355450e8bb912f61ce408b8571025e36045428ca518ae1efc3e1404785be07441eb80c103aa0a0c5738279146a317413682250c622c341578327064a011c545406f80820d340374227943a13d433180a31446364430f8d411962373c5ba88410146198c5138a2316ea30941cb8c070456187c6a0817d196230dc3ee891518e6200c50f81d10ff20b7c3fa8d911b9e23842f584b91c3e12142468d55044e1b9c6d38c1502d607ec5df849b0a561d245428480908308bc70787f502fa32c461b8b75184a0e5c60387dd122a31cc40187bf119e2e7c3fc87491b4e07ec5df8b571312112c4aa8a3d134e2e5c6d78c571aaa2a12206c7fd1a7d08be0518c25072e301c4118c370ece2b6a115cc87081a287a113c227045608bc5ac81b28e53257c48c895d1081198e0518dcf144e187c6c887f514461fe46a0817d1aaa25ec5ba87291c1e248c4e58601184a0e5c60382df196230dc3098265015e198c63986e7182a233c6d381fb143a30840608453091228dc2aa806514320954318846d12620a2c144827d12722b54518806b1729248e0e28a2690871d2451e47298146289c51182df08e623842f58c83092227843098a1d0182151c1458beb0cf616141d3879901251036206812e8cc71f746c0870b1439195e1cd89450075187e41e861f0e16287230fc7fd144e287c203847314460b7c64188bb16ea187c50f879312f21c9432b86628c3f0b7c51382bb080e11cc47087290bd6065c0ca84910c262784278861f058a024a415ca990f291ce601e8c348def1864348465d9b221efc5428d911246314232bc53d0d0628bc066451598aa247a24fca1f0d4a236437b851a827b0f0c2f18b4f093e04f4316873f12f22dcc34e8843058e197441589ed09ba014432b85148cbb04f4163873f0d3a197439c4c29976221a461446a1944e099450881c50d41157e61d855e9843387c3a4884496ef1bf45aa4571996215c255aca1f0b0a12ec5f58b76954b1a0c3f985451569282e2448cd690872dcc2b38c90819b14f40664835961a1ca22b8c52b038a15c4097448198ae26946d78989172e112c64684808fb3178c359813d19211f0e4678aa710891d6e3858a1c8b7f1d6c2df470f9006308227ac4f5144d1a8662582508b1b260c37e44f588a607140cb8195181d04be4b78c37184a208c62a8c3c814704bc0518a1e881b1c2c5db440b977e2e7c26143859b5e102a097c385025d102e49186a087ef1fd455340a3870a289c4de8811057a028c31a43e999ba130a15eca27137a2f120f2c7d90f9a22c20c4ca2713b6347a097ca2713b620444758d1e8143028450d88bf0ffa289c4e085a50af213d450e812f057a288c16f82230b1a287c14183a708160fda097c733039e287a050ca1d1446062450d82df03ca1d443fe88bf0af2272c5fa87710c02169460f8513074e1824314870f014212446878985130610b44bb83dd07d208da050ca1b117e1ff44e585a505be07945fa83a70af2144c3008c1f0c1218a436180a1143e2a943b888050ea204bc16f8a1b0af211f447f8a370819))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c4118adb102a321c50f84e113ae266445386c306ca373c70f8da70ff2286c54f87f50bfe35043de87ff09de26046aa8c8918be0c7446588690932359a1b2c337144e0284270847305be286c1e080db18c60da41b680d50f4e2c3450f832b125e1b5c5c38550866f289c35582bc83ab23e40ea43358ffa342a18ecc5f063909862288260863b2ec43fc42e793021fe2153c48d12d504f661b813c830b1efc54281fb18ae2efc6d78184850b119423082e70ef106165cb818484c3269466e826084f3355462d426d883a1dfa135c9f70b8d061624d8c8d0c4a0612130c8f9030b26240c2422f977e0626646818881e722cc07941d5972e062651e8a79116606220ceca3d0d2a062671880f381e6112a0c2ca3d12aa112a098cc5f00eb1fe462b4047808e1c94098404780ea289c50e8046814733ac5134047808e288c17681310146030c1528697183206542e68c17058e28a203aca1d00ea04c40c380a3008e033c1358cc7144623ac40886a50c26062456682d10aa6120420f40759446011c50e82ed00ea06143c081cf0261061650e8a23008e065c0ca8697008e288c1768a1d02621a941f088f7120e01d440889e11382234405186310c2e11cc44a88a507a62e440c28aa5061901d602380cf1446204409886a50c260bb44de88eb163618040c483c501860a941ba837317fe222c0ce807480ab32c45578054835732340d5419d9382276435286fb0eb629843774131808e288c17681d50262101c5e08197032a1a5c50e4131808e0f2450f81d514460a14176819d0e7e18b40e880cf107a18044e58a1d189a0a0c06182a506ea0dcc34b8779161a1e1c68d81311a9e098426a8c23090a1e5c18e83471426132c1128d2302ba29420eac19d144e1aac15341ab8e920e7a0ceca1f0e16287206ec45111ae0fa2040c46d0906119a02fc8f1021d011e02f8bff008d01562188cf4808f020406e84a90c02288c16f805f1022275c0238a1f0d4a184c25d88eb0e4a08b44f789f500aa000420d82af000e0b6c1628bb30b42254c18a83a7130627ac3b6895f093e193c238852f11e5015602f8047143e1a9405180dd0102288c2548617143a275c25d8055054a0304309860105be0e6c03a836501362fac2a340758736028c3bc8b0d1a362dac27b8c170b162db4145819d0b210156152861313ae0b7c15d84e1080e343c5e0819509e20154162809280ab101c2398c830f4e0cb46458aa516d1011e02f89d71022020406e84a90c02288c16f83d703a201544de88eb143a030415281d5146a215414182790ef218c40ca8b0d04ee09b427882af13660b1425b81ab08ce01d42c180e31516291426a87d707e20c94023841915a906ae242848d066e0cd436040558952074402f89d71022288c16f80dd05760f6c20385eb178212142468197032a13c402a8a1d01820754141822f154606ac16283370cc912e6095812902122a8c51c83ee8953073c25444ab8dce2a1420544a9943e1c2c50e40f9818203e223fc539103903e613280f88817369c5d888691072102a218c70b1909039e4b886850c9d020604080c11439020602f808101ce073c50f441f830e12a45ba440d9b22235c4c58bbf0b5230046b14241800e0ac415440dd943a1c2c02f8807143e1a9454d805f143e028c6588c371772045c6c08c730fee32145118a1d01822abc06e8dcf010215c440a8a1f13b6201c4e086a505be23ac3af861313de27d4120847311a217ac6878c83182616fc3944241943e184c39289c10d4a1d244758c37184a276c25d81171b0231cc642860110461fd43fc8d911c1e20f427e8d41074e0c543df88cf173e090416f84890dca28dc2088d030c62048c327893916f5090670f89a51aaa2a1462b8aa7177e23e451e88b3089603cc7188a79172e235c6448cf5174620143a8803f0f55089e2978cf083b730444d589a90fb622cc2258d3701e5075e5f68c8a8103061c25481d680bf017c1138a1d03b6288c51382db01820f5c20882df0912195c31683f50dca34ac680862308ee11b439f86010482020426a84df09b20f2e551810083b728740ed805f14460a941d9ca2703aa1de40e884e5002e303a163c62d0d3e1d7439284f4854b017425541e7944e101c5e086cf06de2c320edca2305be289c051805f044e287c15286b315661a7c3ae861313c21614240862d0e7e136c27a884f0f322ecc50089bf182e0cac0ca8b3c827b309449a412f876603e202fc9cb144e04bc0e882270c5a1cfc3008a2305be01b43fe813d0922090c02f841109c6155437284b3081a0f740ed84d504821444163857703cd017e0518a27144604f42488243184a0b7c67e8e0f0ff2089c02f883d083e35046aa897b072e301c61b87dd122a1fd44118d911b9e369c0b58c2103f63054373876712e90bc602e8778827b1ff41138a2300da0b7c300873f0c5a272c513812f03a204f420884e309f6155437284b3081a0f740ed84d504821444163857703cd04f6513822714461ff417887f50ff2028c411812f1b22017c6e78c37027a101c707883d1a8228745dc82d112de045c612891518aa25d44018da702d635541e541e79942079a1e5c887184104f650e87f51b4e364451187f9044e017c6aa897b02d6289c3fe82f1014630dc5ba8c25072e301c3ee89150e92387c643862d1046272c0978dcf155e) (ReplayFast.packedGroup 6 0x4ce05087fd143622fc1118751035a04cc16f89cb023628745c98b9d11b62b0c0b880a30bd615f44758617168e1e6c2af41718266286c08d8751117e1ff40d68a1d17262e7446d8ac30446084470787f9034e32c45d0877b12ce1f1c3e28a0d1a82168c50d88bf0ffa06b450e8b931aaa25ec6e78bb9139618043a88b0304461fd44118c25038a0b7c6a48c7f140e30dc6d387670dfe31cc373898102e2059c0b6896d04f61ef43c587a516c630ec54281d1176221a20b8c1ad034e0b7c50e8d4918fe281c61b81c51c1e286c3a888bf1726373c2638c690af22c2c1118a0d03c605c41c18381095e273c4df831f06de07746954211943e2e1c4df8c090bdd073e0d6860114361d440d382df160a14e434186310c56192423f86e51a3621e420d841d17ae287c4f08b871aca073a0f1c9b9035a04cc16f89d711d626f411688c90d8628dc0f14171835a069c0e280fd1a920a0c4dc82df02e2165c19780d711921de436a844103c717fc3d141d181fa30820d3c1d11436069c2b98861117e1ff43b841d1834e04cc0d682df04d62ffc2f180a3143616b40e88741117e088c08d8ac303c6302418641d19026159a0d3c1a708f6286c2d68741026606b416f806903a2069c3998a1c83a3287c55986b30c26278465b869f0eba2f74378887913d21e6c36f41a7814204cc3168a1b0e8216b465b8a1f035a096c0e88441143a352413f806d035a180450d874105be069c10881910836356c6998b4a84ff30dc5c98dcf0c021eac16f8bff142203f405189cf06de383c5868d2b08be346c1ee8ae90f4607744df425b826618b450d87410b5a32dc50f8a1d050606b46a481d10c021eac16f88f1083610742088779161a01745b28aa917fe26e42a0858b15161c6c0e7849113c615bc30a8cb884230b7c5024133826606b450e8a59143a04cc0d6820100d20b7c39887350e56043c45a873311e20a720f1ca1b11da23bc4df869d16e615920efca1b0f462adc33f879b18f504ce0998a1c82e3131c30081c514361d443188197032a1eac278890113722f644f18ab7065a1e8c3cd86090cfe17fc5c686c3148504ce0508a1b153e05c4300827f0ea206b40ef847d0b1615042998539052604cc4f1890101ae00ba099c1ad038a04cc20d841d174a00bc3bc8d490ec2287c04d8613156633ca099c2df035a1b943fe845d1422305c669836f0f460d1415e833b042206b4508836f057a07144e7828304b6078c5ed82c7028e0f9c1e782b506f20574099831284b7071412d806d18d908461708a1f0c26199c2c041df835a131c0b8860104fe071450d8751039e278c22d89d313c2277456789010ffa106c20e8a1f001a065c06b802f05062aa45eb8caf050a150465381df197227cc24880e7160e084430a865300a2026c38988670a750b1e24682df17b602ec1e78324857b1b8c59e4293832e11540ca89b6839f06b416f8a3714361d44149845f08c2106c20e849119a60af43bd8c2505d21f1c411848f186e1d9c37f81ad083a106c5d2849105be028c7078b931b9e286c54f8d410e9205b43de82cd17ae0b1c6438975039d0b3650f8613058e2ad215ec7a3160a32bc315862f143e184c5c38bd08527387c16f81ad0146383c5c98dcf098e286c54f8d4110461d240e28ba10ef6309417487c70f8a1fe40c88197032a30dc2788b3d0ece2f6420d86ff1a9235744b48a1f190a369c04d87f70c261c9461e8bb915662ecc6aa87bd194a32c44bd86e716c62a1461440a3880e1e0462580a282e302840d6827f132226744cf89ef02e2287450d875104fe180454f861705ae275c0d682df146e0a4c0af81670e4a334c1668a1f08c2106c6a48b0c852706b416f8a370c2e286c54f899f13ae180413f8751052627bc4fa89f9133a275c16f8a1b1a920cbc31882bd0f560b8215ec2df146e286c0cb8195161a1de427882af13660b1415e84668527287c25d8613170e2ecc6b28b4082e3185c4eb860114361d4423e88c90b1625744af85330a7226e43d287110526082c28d81710d990cbe22f8a3501ae1de216bc1ad13de27d44cf899d1322275c16f8a1b080e11cc3c08cfd11c20d8c6878c05032e065466984f105ae11e420042d7943e0b8416b8d4914390b5e16f8781032a065c4708cfd08e6101c50d87a717aa0b1415ec32f156e1d4c469427f835a071450d875105be23c44cd8a07186e02843008a1113460dc41b78dcf1a562c345e0845f1a36383c2c58533137e2e1c50f89cf143a0776612876710460ba43bd87c70dfe286c5c38975190e287c54f8d410e9211dc2468485183a073e5d0877b05d21f1c3b386ff0f8a25a440184891c3e369c3fc8bb9089a1ffc6148d55150906b651388eb081e28740d681cf143e0cdc15e8a2713ae23ac4de86af038e0bdc14186c70d861b1436489ef13ea204447589d7143617fc13f8631144a1cb40ee8c9f00021e6c5d28a73156e1d4c287851f0a7221fc2c4427f8bfe1ab44f789f5102223ac4eb8a1b0f560d5450d87ab0bfe20444de88eb13ae1d4c496893106b625c416b827f0baa174c29642d7862a0b5c3c2805118f50d56170850f0a3e14cc442887f09a2206461d42e1943632b444f88930f360b8459441ad943a289c40881ad11d628520d6cbb917420cdc513835514761dec65882bd0d4a24a461b81ad122a31cc0e382f7184a)) (q (ReplayFast.packedGroup 6 0x1e642888b91062a220c22387708077145c511803a80af045402f837500ae145c3bc877f01c235541b181150142062c02f837500ae1de460b8bc318e21dec1ca8a3b166230dc0dc8e1f1b4e0ddc1aa87f51b221f1450d8c2510461d9c438816308de31840b581750e8a348431685110f02383c0a28a1b0e8a02846388823147630dc612876710e21dec1ca8b3102c6288c3fc8d9113c2275c22d8a1f190e13243798a4b19aa32d46a0865d02bd05166848a6d15761dc40b6856d053626fc481814482eb05d406d8a1c82eb06e470f83550fea017c6d38d55014231c40c58823147630dc612876710e21dec1ca8b3102c6364465886a9162207ec3e2846f18c205ac08a83630f02383c511837500ae1de460b8bc30a2e1fe40e28a1b0a46164c145815f13ae23ac4dd8a9713ae228444488a31122182c2a68ac282bf1fd43a482611b5e315c0ba88c281c335541b181150142062c511805f06ea015c3bc8c17178631c43bd839514762cc43fc8c370372387c6d383550fea36443a48a1b02be059c0b7868d13be23ac165878108ae383c6128cf91a721d9c5128cb110e2058c2b681cd0d521ecc63088cf03f609844228daf076e315c4518593150a0f8c6a04057944606e402f837706c60d5450d81150656038402b8a1d007a0fac02e802f0a82164c0d681331446287401e8a1b1a4208f41458c66847b0d546c8805f1b4e1fd4050818b1446287401e8bb9050a31c45d0877b072a28ec59887c508de286c0e283730372003c07083630b2631840b58d55104630941958c371c3e1d2408a85dd1a420f3c657839119621e043158a1f191e2c447078613026207ec6d78261094e154c60b8c8a835b0e2463c41339a12286c2888abb0ee205b43cc856d09fe26fc1a782f5067a27842488a1f050604ca0c5c05f06ea0dcc0e28a1d01b606b40c541b986c604543728a2280bf28741b181c500be06b4212405f943604541aa80db117e0d8c0e28a231142228c191805f0dca0f6c69083cf104a046c29c8b350bda18bc585887b143e0a2c2b689e10c2626fc51286750f3626144ea8ab680bf0d5451183231132036c08a8ba7143622fc1b1805f005e0c5c0dc83c480bf208c05081c514360d8c412835514460c8c4dc889918e21dec1ca8a3b16621fe461b811501b622fc3fa8d911aaa017c316862f194e32c41bd8b350f021b9414581cd18e630940ba8c851c1e387c4bd87671a82292c48f87b3150a233c62b83f7073608f44508a1b11122bcc03c89bb13ae224445183dd022a1e2c2308b3b0922182c56143dd887a166459a8a1e80bf0d545118323137222644508a1b022a22fc1b181c500be0fac06d88bf13761d7c5fa8a6d0af622f41b28cf880bf07441bc816f071208dc02f8cf887b7045451183630dca036c1bd8c1b116a287c35989e111ca12021e7c82516090f164dc81c514361b942308cd314da0de44c787a283c7288c06d837b09f6306c0f1439b8fea36443a4837904c2023c6864389978626b44788cd286c70d541918195032e145c0c88a23143a226444888a306aa34241f581870c62286c08a836314460fac06d8ba7038a286c5828683057e0a2c1418509143e018c0cf89e10c261bf45c78049092202343ce833d10ee0c143bc83d286c726e41c489d711d626ec5fa8a6d19f20d446698d010ef20d8c5004389838a06540cb85171446287444c83551a120fac06d8a1b022a26e405883788647056c11140b1830e0644318816f19f211f451b89790cfe18241a88197038a0d9414582bf171a2c1c2a08043199e0e24233876d13c6334c65588ff0d15010e0cb84590ef2010c4a0805909960c4c058832286cb19fc1a8836507c90de65368abb0992333c3cc8c9b09610d961f685090eda018c3bc833d1282132a1b1c79d12822cba1adc2c306850d565118b9314390a6e4dc8a1b12b20a6c53a433785ca346a192ca27032a070468c88eb143a289c13280c10e161ec43dc8a1e85e30a7434742e1944e1ad44ed880713f2212a16bc8bb0e2e1d6a16ac195001e004c23442cd97be282a163c04701410af66a087f902fa25ea15ac467082601ca14ec173186e208c28a401981820062142cc7119260e544b78b31186e30944118c55173103ee042812501f509fe145875d04a9054e262815284f726e455b879b0c6e286c3a281de839f0b9413681ce84b7249466a41dd8ffa286c45f82230f46077453641e3943e1d7430989e10d66288c1728223137208b423d81e311e223b44f38d5314d219ec33f86e083c726e41f582e503c6255c19c81cb05e2354a116c22313721ff450d88bf143e278435987450c5a18440e281df11e226fc6678b8d0cfe29b2111c7fd143622fc108c16702da2aea0f1c9b905ca1e8c55b835113be334c3ce8d53148e106c2658c390fc907764f1863883a3101c53141cf8a9e24aa0d6c09d144504ce50f81bd13720c542028132834f16b450d40a18142288a0b8ca1b0b5a131c0e28a1d1296352463f8197032a13c425741338ade0b5462240a1835a069c0508a591439028650d81330b56169c5558a1d014205c450d8133035a287405082df0146138468787810c2e065c0ca8cad0e1213c40008a1f145634d20b8c9cb137e073c3fe8171034e286c09981ad143a02844a58d49032e065463f8b0d167a000430b8cac82e3287c2f789271811) (ReplayFast.packedGroup 6 0x20540b587f90912093c60a81fb1b9e2efc24d8e1f002a005c0f181ab1c1e2e5c6778daf0c62315c16580a118e230945d082e9104630dc3b3891f14362dfc3098d5501262ee45428799106e35043de897918f90b2e6aa8130853723ac3fe82810f3a25644ae895f14ad0a0600388eb1376004400a8779143622fc12082a90f2e2ccc62c877284c30f3c50e424f9aaa336a123c18f006a373c0508c71045a30941cb82e90f8e2cc46588c73039a071400880150ef21fe42be89d713c2383c50f8c870de628846d3852b102a093c244848f048d093e22d84c91a020c8c4f089d7014215f44f18c710ff2355412780650bd2000c6068a1c849f383c6e78c25072e0ba43e38b3118e607346438a21143e1bcc295881519b6078a123c1e3149625fa11ec18f006a373c0508c71045a30941cb82e90f8e2cc46588c73039a004400a87790ff2124467e8a091c1e30dc41187671aaa318448f8cdb047a275c4a38da703c508f60508c71045a30941cb82e90f8e2cc40c78cb118e6004400a8779092228246aa8823186e1d9c48f8cdb039a31844c18cfd1c1e27ac3b682fd006a373c0e287f9143622fc19187fd000206b4582868304ee1d543a78393085a180c2fb8771195a02342b681eb061a13242a2877316c21e5c4468da710ae252416284a103c506b667c816f17ea06b41238cce831f004400a8779143622fc19187fd045a000455687450c5a18cc1278a1b117e2ab43a2809d000218cc00880150ef218b419187fd0922122439583e514da132422d823d17e622340c7424f9a022fec47481ad143a071452380a9199d091e0548776847b1244049879909220e9c33d422d802200541168a270ef2043a116c017002a143420d89f904c6275c0c38ad9151e071c53e8a1c8443003400a8ce683c736443fa83cc839f06441408af0804b1efc60a8025196906b627f834f1445062e3ce8b268287315c4198130826708dc66989ac8163106c58689ac814b170c2e28b0680af08843838a1e808726e401dc3a7062a18244e34035943a288c01d804306e60dd458680db143602c42c980a506ee0dac02b81c51a12062c1278ca70422063c0f180db00760714021837306ea2c3405280b10316093c65380351436164c1bb836b00ae08744f086130c22142c1868911035900d668483eb1436164c1bb836b05ca050c4f18acf0b5e073c60c87130656220401a8491016631d409941e3882217320c7c21d0c1e18240c785110ee215b41868b610cb22e320e7c45b066e06ee26488e8835b0cac0a18c190b99062e01d87f91a120284638877b072a02c461282e91662010c1b98375161a036c50d8593014a369c1b58d9106ee1fd402b821d0f8a1d24172828b050e0a0c61b8a1f190a208c3b389e10c26292c510815f09ae11bc3c086e51c1e387c6aa8c6102d6050c3168a25007e32c42b686a90f661dc40fd885d04c22d746d787c90261050e1728a1b028623c419b8c17199a33e20a1c9b90f46304c4d68bfa8163010c0e78a22814b00ec021837306ea2c3402b821d038a286c06d85931a12029401d8a230086286c0e78d20814b29642f68b43079e0a2c50f8a250ada161c58582030b35010e01d8057043a071450d80db035a039452c8043014a050c15f8a9d05160a0c50f861301621a0c5d6864f03721422058c0a5008600ec0d68a591436050c54e8be30ffa062c19188bf038a02c20dcc61d0bee297a0a1c0a5008600ec0d68a590ffa062c1918a1b117e07141c58bfb016326e40dc40a5808600ec0d680db1446318c1de818b06460b9450d88bf00ae08740e286310c56329c51280a50b261e045a18cad05120cb42b68a1f1616172431f8bed137215043d0802f10f22f6425e8782808700ec50d88bf00ae0874021862b144a19143218cad0d35010e01d87f5035a32c40508c7117421dec1ca80e514762cc463981cd14b2208c61b8c250ece21c43548815031636444bc8d410f7e233c1728a2308fa28dc70f8ab11436036c02b821d038a1d2402185dd160a1a0c5dc82bf11ba0a2c14186a30a12287c1fb8c890a8a067c37e88d70c3a343c1868e0f02860982021c03b0ffa062c1918a1b117e07144dc81b90076062c19182e5144606b452c847d146e25e407283eb0ffa286c06d88bf038a0d4433f804308fa1ff41918a1b117e23c447580b108bd010e1e289df032e0d9430f828b057e2c1c2a0804283730de44dd8a6c835b288c01d87fd03160c8c1728a1b117e02740d68d210c5a26e40dc897112ee06ec47f88f111fa1eec3b68a6d0eb20f920ddca23013a06b401d87fd03160c8c50d8d21137206e44bc847d0e8a18b41f582e501b622fc0dd8247146e08b40ee83510cfe277c583861f0a82010a0ddc1bb1436348419182e50dca0f140ee847d163d06ee50d8d211ae208b20dcc62d0076286c690818b117e07144748d3913760de20d6c18b0076015c10e81c505ca036c60d868903c622d450f86b30516338a0c5cb93144505d6145872b0a8d057e11a8a1f0ffa16142b1414594461b942448b4d032a0d6c18340e18376139201dc03b0186288a01dc37306ea2c3401d405f943e138c621403b807635c4511403b80760bb4511403b908e287c06d89a1050e28a4309803b0516017c514816702de107431683a71aad017e0078c19143e2784309836b06ee305c31680930dfa))) (q (q (ReplayFast.packedGroup 6 0x2e614d82910172061c01a8a271806287c4ed80cf15da2a3a14dc0351022289a148ca1d05210a66102883a852300d41708c1b143d08de03f83a511c5059611b8c2681b3059451340b9817200d451385d1117a287205cca2305ca286c1318187006a289c4088a1d14fa03640e0819f062202e4529428184ca10ac21782b114a63324183425f943a2ee455781b484b3383c70f85f4848f0b7c57f423d8992131c4e6825f0c7908de2478a2283f31ec451341d393762fd20dcc8f1021d067e0e28a27038e06dc0cf884a835726c4513419f93b6287a0c7c811144d05ee5fb841d02a90596408863482870d142f38a4481d3184c4f080e902de05940b68bb309fe0b0c244834f0eed03a6053826513c2039c30987fd143a03a443085851a2e21fc0af877110aa096439886f481d3369c3fa8d91045a309405c8ba305d20e5c3e380a7008e31c459887c51046005c00880150ef2350c61b876710e2058c23789e101ce184c13281c501d203b4630816b1aaa2ee450e8aaf0d262c440fd80351b9e2efc24d87490ffa0e9c33d850909220bf44c183d30eda018c0a182fb0e4232c43858055190a04c46d78b9702f6005c00880150f3a252449b8e1f0356001c5ea8797084e2cea0bdc17b190a1c8465882fb006a373c3fa8d9110b610b45b782b9078e1bc446a899f092e30441cf417b8da20fc446c8b3f067a2dbc70f83d103b624fc404414397f6136a076c6310c5a0942074c0c11439039e58c817481bb31c40a140b9917e1ff405c8211014e08b400080dd117e1ff405c8211014e08b400880150ef2039c318862d08a62872073c0bf014a19fc53684c9137627144e18051038a12cc4f18bf281bb289c4fc89ef13ea26ec5fa8a6d074e03743b882f310621e5c0738631017e33e422a8b0912e210b43a781c704ca2c1c5c6831f0b3203a450f898d04a9039e00b8011002a0b3447589df0dae04ca06ec0a50ada289205fc2110ee221742888cf91a02334c47f88fd106102e645f80a70ffa08b4000815b02ca14e405c8a27017e029c1168d210e16287205fca1f01ba34841d38265143a030463681750c62029458387710eaa16f43a785c110be03b42a280bf0b1a146a05fc7fd0ee2289c060826518da18c40ba8035115e02fc17e86fc817f1ff421689fb12e2039c5018495017e2734489869081db19dc2ad82fd05f210b206ec011002a1de400b8d428173029c11689f913de27d405c800117da14e40b2815b117e1ff41d38149144a0c340528b070a8a1dc43a785c1143a10b42ad8cc505f22a9205cca1f0e162872053c7f50ffa36441168c25072e005c00080151436028419188bf05d21fe463887c71662063c5138d1913ae26ec4758cb117ea073463980ed074e02e435d89c9081211cc2708c370c62119c70f8767014e334c48f8a6d102a093c29c8c150c0a233c60986130c1e35545bf8cad061a04c43f4854519122d8420688a11b9d02e61168a1b0ffa063c51389bb17ea0c8c1d380ed014231c4612839705d21f1c5988d19196231cc0e688eb13ae2f343a488bf0fea364400080151c1e05ec06e818f144e2f340e38d191436000413b81b901721d5c6568255143a05245f440b9943608b43a78323031e2f3451389d711d61ff44dd8bf513de27d40bd83a701da071c68c8cb10ff222fc0508ba10002067c05c856d177231c4612839705d21f1c5988c73039a30dc3b3891f102a17747078a270fea364441b880f182a233c0e987f51b221fa42a28b5f1aaa3224450813111ae373c5538d7283a70c342cc88f5143e321c6a086f305321a8c6aa848711ae2a9c23a8cdd08a2310205cca1b0ee22e3c216875303f202e20dcc22d0646063c51388eb14361ff44dd8bf51c1e03b40508c71184a0e5c17487c7166234646588c73039a1d243fc88bf0fea364400a8a4f086a327423e897919a630dc6a082b50ece200c70f8d55123e2c4454288cf18ae2a9c22884c319ba369c6d740dd960a13745c68a4f086a32746a0859908fa334c61b8803056a1d9c70f8d55123e2dfc58886a31912233c55380dc835b1b6c024417b838e286c00b801100020054318817b144a0b34099861d0ada1e8c0e98cb3116d067e0c888251439063e6d38247045a208c11e818f006a373c0508c71184a0e5c17487c7166232c463981cd002200543bc87f90596067c4758065141233f461b8e0f0ece247c40a824f03c5067e00880150ef208b40c78cb1006a08f412382cb0ff2067c00880150ef208b46808247047a0c8c50d89ef13ea26ec6a88cfd0bd22c143a7828105860a6a0cfcd01006a373c0e2832314361ff45048d5119fa08dc0cf800106060c045f98a1b02ca1a0c507879f03720e4a0cfc2ed160a1d5450d874f014231c4612839705d21f1c5988cb118e607344118a09186e1d9c48f88151a02383c6a883230ffa00044fd89ff05220fcc0d686830726067c2fb861d195a0c343f48d410ffe078c50d8a9d0e9e09dc45f80a10d060e4c30185f7195a067c2e786a7143632b445f85cf0c3a0c343f98aa5129a24f441383f8835b34040d68a1a85db34041918a1b0ffa06b20cfc19f141e19e430987648597286c45f83230002122416589ef13ea23ac4cf8cd30f4614a429c8cad053617643a7887a85971fd46c880a118e230941cb82e90f8e2cc463981cd1046123c61b8767123e) (ReplayFast.packedGroup 6 0x17e450d87c90d9632a465840b1932a32244dd88bf0f263382043c02913ae20440e28a1d0506100c6a4808105be03e46948a4511d6038406581bf0922000c0588113143a3524272841b010d044e50d80f51a421d8c63f8d2b000e0aaa070c8110052275c16f80f9109a026c0e28a1d0506100c6a488eb012613b42d086151646000c334872709460aac0708b0d1436346c41281038a7232bc0a5814681f300d40408c711772324c1ca81c5143a0a0c2018c2502e62cc43e280bb050a11bc0148c611aaa1e6440887f9186e369c1538d491b9e208c70f80f9108e23ac50d8ba1104a252c3a48113090a334c3de869319b6045c4fc8102822f32c451a8a7d106e0e8c62f831d05ce21a45df849b134a2ed44cf85290f02383c47c8a3d01e638c453c8b971b5e2654644849d1a15044e50e8d4901f2211c50e8d4901f21e74523834d068e1d8c0e28283080602c4040879b0f32204450d80f51296119463f877909d60446195859f061903e60cb8195161a1de464a40f5874e03d413b882503e618c410a40f581320c5467c8d3918fe3542058c0b11a0102ee01489d71022071450e828308060a9c6a48cff0322073c2478061143623ac4128d5b04ce097416f80f504ba099c26381c506be231c55b83490696089405d821912ca13e42ac83a90e9a132c04d821681eb0264065879d0f320cfc572822501ea0b7c03083450286058433882170222129207ac31519f219ac4ef40cb95de2ada04ccd21071631fc6a8408787ae022c263800705c626cc157879d073a218c694405f87e20b7c0de805f1055020602380a0806325e42bf4029944600a408a8411142e287404c84fb09c212240148115038a10445a68415146e020423b80f500520454244809900620b0c3bb4031805204542448415082235445a686e50132045c01884fb184a0e5c60387c7186e369c3fc87f509c2383c2aa89bb006a373c4008d2b174a0cb40978a1f190a276c0a48671010e175c5dc8cb11aaa2a646388d41050a0a7409e81cd10061b9c1738a85173e2ec40fd8bbf019635046388d551b4e30943fa80351b9e208c1a88bf101f22d4c3e48b050bba322413b89951b5e2d5c5cb89a7147a03cc71888df092e113c46a8ba118923642065c113038a000c582831304ee250425080ca822733e40b780f881eb286c1328047018230b407a8489005204541618a4681eb34ac03f80ff025204ac51c80f50226030425e84a1097201da089cb151482332c5d4850509e20554160815702260ec41d7841107ea2b1c26f828907dd03d618780f4825f07141418ac1057e074c0f440f9917e29b4435809b1ab9032e001868306260e4c3018b82813300c427d84e1082215542448029022a0714400809906960d2401884fb09c210442aa8489005204540e28d51082a28dc23b82ff06120c145928ba501f210545d284111a56071402f8265008e032c03f8671162a040412a8289098103e650d80a1149e1a0c582839304ee0afc301827d05121e0c10c8c6a8133132c5328149169a354420a8a3705fe0c241828b251a562e941968941162e1284278808703a60e9c67c8393160a180c6604031937612240148115038a1044400834510c228743728a37006200a408a8a3708ee10440408489082a2d340ad84e71582088c385819301820a0c1a28115038a017c26580f9013232f46954031943e276c57d85850592045c42984cb111e21f4018815b02ce09940238c490a260844046866e8063286c05083230b1e15d426382db1aba09a458a80311a55045e08a879d148d02d626280470502341405a8c9681f3087c13a40298052288a02ac2df09122a641cc812f0f2900a64dd802904ca0acc0e28a1d018203b4400806509c20a7c10e80551abe151c385828b143e184c0a48553061a05dc2848591074e252468a40558fea28740148aaf1772011c1598c37104613ec6128055006a10442aa84e105be00a450e8801117e2a0c1c688af133e1c2c2948a1f043a0bb202acba307220a1401a820b117635043ff8265038a030446080f912de045c6388b31075611bc40a8c2d00ca138470787490ff20b7c2448dcf1aaa2a641cc8a8514ce312402f8bb10bf636443108055173e1a8c658870b19120fdc64288d7177e2d445cb8b5718220672105c9bb00ca00d415984110aaa138414f802904ca071450e80c101da200445489f9133e05d438585290b3a2bdc50f820b018a0e9c284821d0b0e297a0cec8df03390bd61d3830d0a8a1422014ca1d006a071420888011436288c45f821d09120b7c2aa84e10052267c2948cad115e2a641f882ed00be29943ca4029843a00d445f8a1d038a2004455807915c62df43ab8599143e017c532802885db1224526830d16c2018c2a2835f1a2a293a014c0290e850ace0c885b68197099423384151a560c2406582b2857309545b5819501950a6e3a28d5884072fe434c40cf85721cbc1768a1f006a289c15c8203113a228c4528897019e0bb450f8035144e276c3ab82b9038e099412a828b013e2bac318889d112e05dc14d8508819f166451389db0a4a1ebc3cd80ce85e721743d642ed943a1c2c39782b9857200d44eb8a2685c3049c59642cb91ae34ba15cc8a5113a00d442542b59b4e1fd41c2418b8c260a6c33d80491306062a14dc6830cfe2e42148cd910fea314a067c70d10ad)) (q (ReplayFast.packedGroup 6 0x16140af8491005901de6848a1b012e1fe416f8bb90e0a35041be8cdb150a203465182e703f626545df8daf09362e5c4d281891c1e101c6878bc112ae075c3188919075a3382016ca811892132a003c0291c3e369c01a808118e2000c64288bf174628ec5108cb1143e288c45d841f14961f7c6aa82bd0fea350461b83fb166231cc37382e70ff22a145d881fb1b9e2efc24d89a5184a0b7c46082650c2607140608aaf08a60b8412a802d0836001c5dc85bb191226546d78b9703b606242278e0f055a299a016ca23054a099406080fb05be07140018a1f13b62c3403f854b021a0424085898700ee132c2508b14805701e40018a1f00520994511861313b623ac5d98081038a27bc4fa899f01ce1ba457b8d47143a026c1d380c108a609540768197034a29fc4328509130600ac0018a1f01ce267c0148a23038a099450e80c101da219430989db1a8e23ac53f8bb3010226ec0a4800108360bac2c1809907a603a4214802c813309940e280c101da27e44cf81750e16167450f85850b0e0bd4062402b961a026403b807f118222fc07f84a101f600ac0868b1506260b7c0594099832e000c0148a1d0182099450f861313b623ac5d981c510023574586807700fe12840f781eb0e061c1c301842d0a8a2cac479409792f21e4c01488eb0006287c30981c5137620040a489db143627f45f68bb3192228742eb862f05ee33b467c40798006064c50f403b992218f43f489790a6e00be5f185108007000c4008a1d0506071401489d71446100c0178a1b064634240e982df11d626ec03c8003005e26ec51182df1002286c0e98a1d1a120c8c0e2828308061d5c2d6894b0b4e16ac15f8631074e2c1405b8abb137220c405f86090bfa18a401d878b094631fc47986dd18ed01e603c840708e60f4c64183a713be10d429c81f71a420f3c3028277032a2adc3f6879d048101e6001802f137600a44758a2305be200450d81d3143a342401a8323038a0a0c20189d70132383c001802f1376286c5118801143a0a0c01a802900f2065431888eb05be0c8c50d81c50806275c4f789f5133e029c2948b0d174a0cb415f89d503ee077a03cca8300f2025c3da87cb159207fa04bc003005e0c8c0e28a1d0506100c01489d700f2025c2758086812f00a43a48e1f006a373c00187f501022ee40e28a1d0506288c2018191050a31c46498395184a05cc59887c508de35044018d910ff235543738c15119e2e7c4d28c3718aa208c658891f150a315c1fb8097172e08ba04cc825026610d429c81f71616172c2b685db0bb202644fc89ef13ea029c0ec89d517ae0cbc63f847d182e2a5a04cca8300f222b40cd829711b60c345de8d74812f369c6d7408791d6286c69086bf04f500be01a808118e22ee46498395038a28741418a23080630940b98b3100061fd44008d910f8a373c37988230052387c3858cff108e2abc4fc8285032e065416f846f005e20543a480791aaa0b5c5888d41119e1fe45428c5707ee2efc24d89a5010e383c0c48b971b4e36ba043c473016900be612817318e230dc62a8871196a0e4409e8ca91745000e5118a1d1a92131c04081c5010e0fc4001826509ca192c624841b000e0bac1558be08007021c01489d71022071450e82830806352450d88eb0006106c20e8c7f0ef22c345d281a70c5a13ac6908745005e16e433f80f90f462adc3cd8110800700a447582df1742286c01a808118e22ee46498395038a28741418403184a05cc59887c501760a14237808718c2355461b89d71b4e35246e786f31046026401488eb0e920b7c3fc8ba1143600d40408c711772324c1ca81c5143a0a0c2018c2502e62cc43e280bb050a11bc0438c611aaa30dc4eb8da7098e373c37988231c3e000400382af05560b1455b896115ae1a4c66d80cb18be0c744348bbf012e208c3798035010231c45dc81c5143a0a0c20180bb14360b7c00382ab005223ac4eb82af058a2adc4b08ad701960a146aa8c25186e2e843498cdb12c61d24649839502e62cc43e2846f18c2369c6a48dcf1c3e1244687876d1c1e02c40ad80030ec603d2058c71505ce2e7c4d287490ff2286c6aa88111b9e387c62f831d10d22efc47c8a3d01e606040588dae812f20e424d80930b42269430a860f190e32b408980031a4214e43b1809719620f1c4ca8daf0ad6323468484b502a2383c53c8e310fc603ca04ccb0d182e277c0708a1b038a0a0c2018d49161a209416f8c171a36026408186151826024c4b2879d1436071414184031a922c3441282df1a360a9c2638081000621bc6908539013232bc0818c8314fa12140a5815d08ee097416c87631a4e0c4a070c7a30e2a05b43de86930196336c18e82e703f62efc24d811711d6305c4ef8a1b129607144128d1b174230dc4eb8811184a020463886f310461e8c0b687bd0d26032c0948117182e275c09587491c3e26944758c1713be346c01a8dcf038a1854081871501c236bc3c08e0f03a904ae53b811282532adc4ab879b0c2a04445a48147152e052c4c985330df104465eb8111060d045e19d84eb17ad040e50d88250205044e4b18961062a342450d811313de2bca089ca1b195a257c4ae88db0a361d4c3a7887b171e14cc2f240f992be257450d88db11b21a0402888b914922bca070cd5518be1fe450d88110161032e6128c371742) (ReplayFast.packedGroup 6 0x25e410180510b5a18b438f81310ca1017e45881e50bae17dc38f858a8037006c45588ad15921f343da8051160e193c13b87450c0617dc50d8ba3061a2abc1538221005e017c511848908220cb416f8b890b0e119c0a284450cdd017e50f805f037a2afa02fc05f143d080e3a3854c8263180c46d8a1b12f222ec3fe8081038a1a6431e87710992023413281ea818b28742628407038a03143fe82031436099403680af14460b7c2f5846b091a002409880ff01be2a8a12dc49b00aa0b02101c9790c5a096c14d402f806a373c70782d6801325e4316826b147e1e4c45d87fd011a2b2c0198771138a216c40b82030e76002430c898306b21a443ea802e85af2e7c0ef8231177d0b261688a1c858f06f41418402858b287c3598611192105262728011029107fe46581fe858332344d48d4b02850afe6aa8b1085670bac11642af9a82186a156cc0712de0e5c5db82f718490aae24d81de854f30dc612828507222c4214bc4c915ea308a149cc71123e2a140568d0703ed0a3e343806e8503269c58e8843028509d66c8815c84d302046388cb114b233fc0c9426786ae01641f3855c84bb04ec06241e3858e31c40f1424182de17f40214215917609ac3fe879312f228fc31e82f314b6308c42d84dd0bfa1d1c39d80090dee1442024c62d143e184c3ae86ed10a21e743cc80490b6a0e9a06ec4730f5100963ef8a850dce369c01280dd03f601545df82148477131c249400787e2001c50e42318fea330a117c7bf119d07ce6d381f284532ec42fd4225899608644864223898e1ac2110c7f5119d087e6448290842f0a2426f83ee824f049c50e40799b2201e2080c08b07ae040210ac9a703b508467078bbf08a2077e70f8e0f0e92077a105c74902b907fe6d7856a83ef2ec443441f393021fd20f4ca1f190e2c3a0f3ca1f190e208c40586f31969078e61282e90ece34c20f0c61314fd072665a8823101506c650e8bb9155e0e420a7c04508f61dbc0d88312803f0f5c0458271008a07240a78d4d003d06ee0dd80c483bf26945dd8142805316b45568028814f0bac05341db9ad6000c1cf406780ce286a0ebc013044105d61328047189104ce0ba813311f5050e0ba814312750756462823083a708a450d41d181420df20e7c047050106fe00186a0803b028411d4007803a001a0adc15b042100661328018835f000c14941a9814206ba011c0a114f500860118020834f0a3c15341a5802a27220cec0a10e09066e20880030a01045601a8114830b06f400189ce8263011c5d5407580ea288a056c31d144502460988a2280ef07346304001943a0da41b980a9015a00040cd818517a6024450e80a9181601da048ca1b02e234645e680e5038e031c0f08a230c260fac3178533117e16941d38b071866012203bc07706e6057c0c28001018e2a3a03bc37300ee02441b9815f033606141328255038e2a3a048c09106e62f4c45080d881230dcc5e981850a0602b444a828b06d20dcc5e9815f0152061431788a5076a222c1798091074e012430383150a5e15141b0419b81b628720c9cc250539062661b8a5507a905d60ba844a830b0ddc40d418186da0da40bc836b00ed05e65868aea808f011c0504177814231c43bd839482eb239c0018954812f000c04b407780ee289a0b8c1d3144d059e5248a26806300c451341618006078a0afc9db144d028e00180a282bb000c0c24157800605c20aac003184105460018c28829723ac513414980060eca0a3c00303cd050e00189888267000c4d7412f9916289a095c595144d00fe01f8a268253000c0d440fd800603f208bc973144d045645e8a2682272044513411180062a4a084c0030c45040e0018a1881f7000c1c140f980060e0207bc0030d9d03d60018c0e81e7052451340e98ad2289a073c553144d038e001890081c3158451340c78b32289a062c003096502f635b8a2681771ae451340b791d6289a05ac9b5144d02ce4fa8a26816327bc51340998d7a289a04bc1d1144d01f645f8d21113501e662b805480ef000c68c406784ca01fc06380f680ab369c3fa8c46805b022c26382651a260304033401f817a35b200dc3f107d622b2003c01b003e1e52001ca1d000e288c24782df00062a8406980d70ef22822001c02d1436000c3388a1e805b33fc003402b8a8a19f2014ca23166e2f9c02a40078006287c0a48823186e276c6428801137601e46588035038a00a46e78e1f0102184c3a488eb18e20fec6d387f51766288c6aa8a1d05ee30941cb8c07166207346398c6100ee30dc03c8035010231c41fd8cb1038a000c50f8149100200a450e82f7184a0e5c60381cd166231cc6308d5514461fd46d388eb0e92184c70f8dcf1376208c13280c108a609fc0cb81950aa6001c5dc829d19b60b9c015814100020f0c3c5821d19162c346a08acb022a0bc43fc8d0f1762383c0fd8b9f177e26940c48b971b5e315c6c88bf718920f5c278807d0c061df40718ab88057208c03c80290e9223ac0018a1f0292200450e8613038a0994060827f0aa6001c0768a2313b62ecc040830d005632b40bb83870a122a542488683074e0b7c61785110b0a00b40af402b904601e4014874911d6000c50f8801006a287430981c504ca030413f8553000e00ac0768a2313b62ecc04088a905be18340bc867f0d060e9c1c38511068a)))) (q (q (q (ReplayFast.packedGroup 6 0x2462f40218a7e162c4128a1c8037001c00183c3143614fc4bc8be30c6228941968a230ef2334c2324007800a32c401a808118e230941cb83950006259c5988c7314361d244bc81c51046373c47880651c3e288c6aa80770ff20b7c5038c370ece21c4354824f000e028c071844101ea383c0ca8da7182e054462f8b7f0c26024c3cc8009011e19fc2fe87c91ade202c13b8c85040e095a004cba1143630944118cb101021ef45dc8836800f00146588035010231c46128397072a259c5988c7300ca208c47887fd1436231451182df140e30dc3b388710d52093c3fc80770a7e25e46e783231b4e05847078473120a242464182f3019a08aa001c0070f2622ec3fe8005038a0024046807f000600cc3b8877900361c2c50e401b90c20e9c002807f11761e4c3fe8acb099225e450f801b0a7a28743098a2305be020405781c519fe114c0608631161a151c618867b0c9e02a412e8491004e0d9a00dca1f10c20e9c002807f14460b7c042851106a2132c50e8453018218c45868c3107da02a45234003800608da004c00901822872004c005038a25e41328793004200243858a1c8013287c4f08613000a02042a3828b04ca0714076809f000e22ec3fe8a3f12f2006c00488bb0ffa0994264823d05e627341d380a50cf6187c4178a1c801307ac30180cd001205bc0b682f309fe2e444e287d500a5009e10c8a46804302040f787fb052d006e50f89e10c260f0c45d87fd12f2071404088f1080e10443bc80d1065a002430185f703d60c342eb84c9047a17a40d182268013287c4f0861312f203340218057064d001e0028265038a02040ba8baf000e038c06f800901c60714208843f01ea065423240098012151c0df813b080e05ec0ac84e88013030450e4007810209940e28baf01c607d45b582b9032a106c07a40059446001424482df004200a45688a1f143a2a64003823912f20fc43c988bb058a006c30989e10f6e04fc29b867f0dda018c3f385850ee900160138aad004200dc3168029143a0fc40048a23117601b4390804904360a0c6a4814916b6083c08f800509b90126013872b0e621c8401b89790052287c162859b0c26278409f8537109219840494027806a00a450e88db0012288c16f87fd004e00d44bc82031a9205240a38a1b02ae14fc3a28ac900bd009e02582c4804300d40048037197618b4511809d0052287446c88db07e20b7c3fe80210102131c51182df08220b6c51b86e50616157402e8c6500ce04a2010c04f080e11cc67e87810afa124402482bb08e6101c4bc8081098e0b7c0de80f70cda03e40f781ed06e209dc301814d00d235640138021065101a600182b68093287c162801b0eba184c31d85b3159219fc049851113e62124024404f810200a401b8009197625e431684c70f260714027406780e207b2027c1ef03da09dc3018c230ca227144e18050806f00d450e80810012131c51182df0e0200dc6b082b30786013c50f86b30eba184c31b8cbb00ce288c0048029143a01a41e1804f0d6618dc50f89e10c261d7413983f1018a288c16f8491091a01ac0498219068103161218a2280cf29740e381cb01de1f92027c2c7143900de50e82c7144600241008a1d0e02287c224850b09f61202014c03511761ff439e87cb005227cc1014029806a1ff445d873d0f6a1f340278037143616b4267871d0051017e50d85ad0f2622ec41488b710f626fc4168b12806f00d445d80090ffa1cf4263808b00be0714004803501021ff445d873d098e1ac430182c9006d017e3e687b70f96020455e862d058a180c08c8b06809f19fc01a87fd11761cf43e0879304d6094c29d86850d061a0427f8205041220ec4e18736806f1ed43db8a1f0d66184c2248a6e8013002401a8a3f11761ff4135867f0d0a1a0c34085110c7a1dc44e2864100a214643e08353048a13fa004c009006a22ec3fe862d009e00d41e1826b0c5a002451f8a2305be22ec3fe83f100360b2450d83230aae16b4124856d19be14fc3a2865510f617dc2eb8c9113e20754466832b0a62018c1598abb05a61dd413687eb12060c1c39181dd006e0472027c73d0f6e0b141648029806a286c2ab85ad0ada1d1432a85f71a15006e4bc862d1446027416f87931176287c162875d0c261edc09f85370cf6018c3f087e6801318b44bc803511761ff400d8aad005222bc3e68be30f8227dc4f98a3f00121a1434186810a921cdc27f82450ee1002601a88bb0ffa006c5568029115e1edc16281bd018a18b410a84c90f9a25e4583864f0e8a180c50d80091a2100a600d89f3018a02046388c25072e0e54511809d186e208c5628b310f8a25e43168a3f1b220b7c1f8805117720a1462a846f18c200a45118a3f003627cc02883f112f218b416f8411091228dc372831b0632013c1618d2b0e420ff40334029842a00a461b8823184a0e5c562808118e221c431687210e56079c32885090c26278448189130f1900a615f8221005d006e0628035010231c46128397072a288c04e8c3710462b1459887c512f218b451f8d911aaa22ec3fe8a1d17720a142378c610406006c01a897911761ff42d8805f143a36440408bb9104635542d68ba31446027450d8aaf054e309414280c518e20e5c1ca87c5186e2b14598846f18c2088401789790ffa223c0988351163e09dc0144131947e) (ReplayFast.packedGroup 6 0x1fe45d885fb038a373c2088a990206122410b823100522efc24d8d9118ae0154007401b8e92387c3fa8011000635046aa8a8514460af40408c71186e0fec5dc896f16623154411887102c61ffc3fc8bb10bf60a9413281c5005e00440018d41006a373c203801b1b4e09d2007c8e11c1e269c3a481da801b208c0018c37001a35040088035010231c41fd8bb912de2cc463987ff14461fe46aa8a85176205f440185fb003e1c046e78d9118ae2ce45df849b001e3224022847b05be00745d180af05923214405851d0f922fc411f802514ce01bc0cc8ce9029d009651182df0a0e2a640ef400f9b221fd4007401f8022000c6a08d55150a288c3fc80350102373c61288230b7632244ca8b39177e126c511800301021fd40078d91038a099406084c707ae05d4012804d0366077a007c011000635046aa8a8514461fe44ca80351b9e29c43a48625028628f460884971b4e2352006c08118e230dc1fd8bb912de2cc46398823001e003400f402580060f5c04084c71446122420882df02120444233810301f6137c1bf8247158e09bc11d8baf04660e6200fc0031a82004401a808118e230dc1fd896f166231cc3ff8a230ff235545428bb1184a3154438817d1006373c0e28265054a1de40168a2300060a943fe8779038a1fe46aa8c37184a31546a08011010231c41fd896f166231cc3ff817d10062a6424482170206007c0f98c85027a00a4012402d805a20e400d8e0f1b4e21a40aa402d8e92387c51180031a8200443ff87f91aaa2a140be8803006a373c6c887f50452369c0ae4029854a030413281c505be020404583d702ea2ebc07a802d0efa08cc56382d4803f007c385400d944600d40408da70396004c0068c71186e0fec5dc896f166231cc0018d4100221ffc0be88031b9e1fe40f98029098e13c408880971c1e35545cf8a85176221a45df81de8053000c6a08011010231c461b83fb177225bc5988c730ffe05f440187f903e6208c0078c2518aa21c46aa8029006a373c00187f91b2200446a08d55150a315c02a87ff02fa200c0f98da70fea1efc0fd8bbf09361ff403e86250416050c51e89a71c1e387c47040298e16321409e8025806a373c6d387f50022000c6a08d910f7e07ec5df849b0ff202041058e1f09c21d247078024801f000c6a080110ffe05f440180350102373c0148a231aaa1fe45428bb1045200cc00a81cb02a6383c1188b9f177e00dc040800e806f36445a98c5716ae01544d38a3d026500ce51180390ef2043c014c2df1445008650d8ba10fde062200ec875143500460e28823143a02046388021005222fc01087fd038a28744f0861314460b7c00881b909f6296445a840313be2ecc3ae85ad0c5a02743a2867b05121bf43238873000a2aea008cbb9143a30940088c8500662ee46128173010231c40088c851442008451182df13c222fc3fe8823143a01b4316809d1a4230dc09e801d196a09944f28b5d170226e43cc8041024e0a3c5008101014a02fa019ccb104d20672014ca1b1746099467f80c11862097c0768c3710b206c44388c2505a232140e489e51446009e16f84fb13c206e445a81e0802328741418c25177202046388a2305be009c0408c711772324c1ca87c5000635046128173166225a451187f91aaa25ec50e81a7004227843fe8823013a1844690850b186e0a14373801f03e600a40088d4917420e445e58bc9026e04b409c827b11e234b40c2836f0f0620d2014c50b14460274316875d00060b7c30989e1117e1ff46c8815b001200bc4dc8d0f19fa25445bc879b0dc1009e658829d091e06440ec8c7f1411007e0cd801e80432ee450e808118e2287c64386f314460b1c612817303d228846588cb5013a04f2002c081000602bc2638004803f22fc31681bd0822138c2aa81ba80370204045899701e900466a48148801f007c111400994463554157400780da32c2002c2df04e201140f88320800700140018a591439000e0028003000e065c008800f038a2ff2003c0031436065c003800306560f0c1868197038a286c659849c800f25e40e285f70041000e01a808118e230941cb8395000a208c6588dcf00061d244b38b31039a31cc003801b0012064461b8a230ece1fe416f88710d5220540138003000a002451182df032a18c400d8007143625e40e280810c1e17dc5c280cd005205b419184c701c603d44f1841b0ef2020c0f78057143a06540e28d5d174a026c1dd825480530c544dc879907b2343c2be895a804f28745dc8027080e10443bc8e0f1c3e093c6aa80291a92369c50f8c8502a2074462f4029806a373c6d38160804f00d450d83c3195a288c0ca86310a7e23144bc81c50ffa03d41918793004e029c586832d1922175c01d83350fd227443f384c907e20c544dc8063059e116c3ba8ab6804f00d451f87fd14360f0c65688c512f207545ce811b093a15b446d88d90e9e02fc30c8691146500260018a1b12f2071400485f70041002600380030786286c29f88c512f20714656800908221de41968a251922175c1308a1d13a220942f8820f1a3a35a2004c00512ce02046388c25072e0e546588a231aaa01dc6d3800305be1fe400d8007000a32c401a808118e230941cb839512ce2cc46398749038a208c6e786e5140e1e0470f8c371c1e1d9c43886a9049e0584220815101a2)) (q (ReplayFast.packedGroup 6 0x14fc00a80bb006a034446283c300d6009401380b7143a29f4412858b0bee17f46568b5b041e17243a980110f461b4c34885db0bb200b401b80ae804301ac51180b7143a061c01e800d85663392005c01f186e02dc4118cb11772287400680a118e2002a00fc06b003e0b7c511401f943a02dc55080d301ae286c5e38025004e06440108a531a6a20947078a23091e0184230801f002a00d405d8a1b1a820f445ad833f17c900860c88a1d034a383c511848f140e1184055801f07a2291a00fc7f9014231c40bb80b71962007c61282e9039a031c5988c73102a005470f8dcf0e92355404f401f816e2874143805b003e3494171822c803f02dc50e8043033e0bda00aca23011e350400f8043143a0b7c2448015017e0644143819f15b9005624482df011e350400f8cb10042286c46283c3008600d405d80150c26019465680810126023c6a0801f0086286c1e18cb10042005450e8065195a020424482df118a10ec523830b00e62a441968631061a175c29a88af00c60fc421b409388ce11946a883d1161a0cb418685d70a6a22bc0318cd8802b023c6a0801f1962028450f86f318e2321c0498a1d030e00f40c1801508c5024e52587c9036e28740bb8c3f017a2cc40068ca508de138470784890ff20b7c6e78749102a203c0498d5518bd024e0658097177e2e7c04980c5143a287c27381b70506122416f846d08ee0f4452384431a8a30341098267189d0316233843b0872291c1a68c0c8103122416f8a1d08260b0c23383d1148d007e02180350176286c011808100d2007c38c408f811e32c405b408f814231c40bb80bd1662373c61f85a30042023c6aa8a8514461fe44bd8c730dce032c04b8cfa817b2ee44b78173017a309204bcbb10bf5023e6aa8bb9143a00340508c7102ee023c04b80bf00d5025e51d8a23166231cc37380cb150a2b4c0d4408f9b9e2ee450e803501422e8450d8bbf016e00bc02f8a231532071c41182df0ff213845708097184a369c14f8ad7041a2a140028837186e0a1c06240219772287400680a10a56031c0478bf1184a02f401040cb8ff22ec400740c7801a14ac14a819c817f122c50e80be818b06442458a1d14460b7c56e40bf8046288c55082df01ae034c0c88415059902f61008a22812f025c63782c08177000c29040b78006346204cc0030c4d021e0018099010e289a05ac0030196289a059c00302e102c600180d8815f000c0b34031800600c2054c0030649029e00182b4814b000c0af40a38006102a04fc00309550276001814a812f000c62040938006130a046c00317890216001812e8107000c09a8a26807f000c01f40818006178203ec003074101ee001811680e3000c089406f800623ac513406d8006196a035c00316cd01a600182a080cf000c0d08a2680cb000c079405f80062f3202cc0030f71015e00180e880a7000c0fc404f8006039a026c003151d012e00180e08093000c3b540458006031a021c003031d010600180bc8073000c05d4037800606aa01ac003016d00ce00180b4805f000c5e9402d8006149a014c00310d9009e00180b2804b000c05840238006207a00fc0030131007600182df014202dc290833904b201644108423084201ea00dc1c7036e1ba2008ca1b04ee098c1d3862f171900365dc80a118e2006c0018a1b001a17745e58a1d179204b44dc80a118e200440068a1d003a288c001828d143617745e58bc9025a26e464c8b21016e148416f848f00c205fc1a3833f15322ada00ec003143a0284638896f1442321c57e8c80802330944b38823144221c46438c5515fa30dc0db828d0322184c2528105020e0044511401b990a28844b789670402288a008c003016e148416f8c1315ba0ce2006c003143a02846388ba10f1206d46128a21190e321457e8c80801714ac0478672800f1b9c6d38293001d00165c581fe8007287400181910006288c16f848f031a117420d874b0139000e00880031a8200d40408c711b9e30dc00583fb000a288c51d87f905be2cc44b48bb9000e003400d8a1f190a008c6aa88030ffe2a145d885fb001e2efc24d878103bd006e0018d410022288c3fc8035010231c461b800b07f628ec59889691772007400d8da70ffe00346e7801f000e288c16f8780803f383c5cf81df177e07dc6aa8a84803b020416382848037200c3ff81f2801b001c51182df0dc9001e0028a23000e12242088bb905be00746d38a23000e2ee40408c71186e002c0018d4107f628ec59889690ff235544bd801b1b221fd40b58187050a003200eca1f190a008c00e81af08cd00760018a230ff202046388c37001635041fd8a3b166225a440180110ffe07cc6c88d550019006e0de80fc801f369c43440079c3e2ee401a808118e230dc00580031a820fec51d8b3112d2288c16f87f90e9200446e78187050a200c3ff80070146383c6d3868f02a1001e6c887f51aaa00440018d41045e001a006c0030ff21fd400380351b9e00446a08a8518ae1efc59c8bbf093601540074007806a373c00880031a82387c6d3820a800b00346588007038a288c16f801b184a0b4434484fb0c5a1ff450f828b0512009c4f08005116a09ac0dc861310c2111c4ab867b0ee2257c125401b803600d400880031a8235545428a23057a02046388c3707f62ee44b78b3118aa208c43881630ffe) (ReplayFast.packedGroup 6 0xc2400c4007813a00a40e38255000e0fd45ef800f012a2efc140807907ae0e3c001828904fa383c6aa8a23057a1fe46a0804718e230941cb8395180e28b463986e7190a28842958a8504522e7c5d8812504ca0fd45ef8095001e2efc1408079011205a457c4007976208a41188210800b00ac0018265008600bc50f80a5005a004c6a08d5514460af401a8029038e030402c8053002a32c40238c71001a30941cb8395180e28b463986e7186e373c3fc82df1c1e208c6428a990912369c0f98a47173e0b0c5868bb900fe315414e813d000e2a145df828100f200141eb87c916021df2015ce1f0e920054658804718e230941cb8395180e28b463986e7186e028c00e8a84802f000c0608191050e17b2009c02d006e012c0098039144600f402281c7001a00d4005c0030512288c1a7804700f600bc3e787d30182099450f8059006224cc01380250c062bd417783bf03d603ac005847708da0c6401f400b9aaa0054658804718e230dc1fd8823184a0e5c5628a2d18e63214510852b19b601dc51187f905be373c0f9802b002e1f24005403f86360f2a006ca1f001a01bc02c403980720ffc23983f5144500e601c82df144500e60018a1f006e184c00a804b0f9e1f543e987d1005a0304021804704ca029401f8631030e00bc03d804d006a2f8c45381c704fe09543fd81a30e0e0c541dd82350531004e0168003005e0b941e480c10086099450f80a5150e0134024807d0772071c0208039022a014c00980cf0c6213cc01d404b8006030450f80a514460b7c01e80450c26012c01a8125021a042c615404b8006287c02080390bae099403d88cd01fd01160218a1f014a013201fc003002a075c4108bc0807b000c00a80c104ca09540e38043143e02940264037800603040c88287002a17b2019c01501c9003600a8187001900b60018a23054900ae0238c71190a292a011c00304ca07040ca82508043387c13c82c0802f288c10883f5091210ec52340138006004c00b81c102f1007e0018265011a02c40e38052803b005465881e2802b008c03540118006134c1ae400b815a08c2001c00305ca287450d800b016e0394511848907d6007c0388015002228740018a2307d6002c24480db05ca0f0420b8c6306da2c3420a846508761e3a008c0b3064600bc035805f117e00441d38433114222940108abb183e33e41a8860912fa15541cc843b035a299200aca1d0006036c6538283143e184c01f8011800601ac450821c8017000c1728a1d006a02ec0058165002a2ada005c0b7014231c40bb8a3b166230dc511801f143a000c06d800b07d61fe46aa82e5177232c403b8c730326336c62f80ad012e00741e083b91b4e003c1b68369161a03542f68a1f05160194309804f002200ac0a083c3010a322436b8499055500ae3418a1f0c26013c032803f00560c32008c0350176287c3098bb3009e288c00f8065190a000c1728a1d07d6036c1e083b906d20db40078da7184a01c441187f91aaa2ee40508c7117422d74016879b00220c341e3832b093234d4155402d943e184c01a80bb156e020c4dc401d9446007c50e80710006002c1f58d5505ca00d405d8a1b1b2202cc191802f00d6017c45f8091114a22840e38b39043a008455d8c1f06a2182466985fd04822adc19c812301921e7402e84671912291c165834709360072010c1c7143a000c06d8a1b122e011450f8283194e34ea00fc0b90005002e0018bb901422e8450d800b12c2258c3de8823002a30dc00f882300062ee40508c71006a02ec05c8069016a2794043401f996220dc05c8c24802b288c50e80710006036c4af83eb05ca00d405d8a1b01ca0594151806d013600cc4858913009621343a2862d0e660144328400b806a02ec55b8003143a0b940b28c370f32288c5dc8035017602845d08a1b104600546698c130f7a184c50f8c87001500564118003143a0b940b287990f3a288c1f58bb9014231c450d8d3d06860d1c5338ad7017202d2008c7990f3a288c00182e5143a00d40168a1a80171ccc1264003977228740508c71006a02ec5d08a1b002a02dc6588823003e30dc51182df004230940088ab70f3a1e64001802d11b9000e05b8015196202846388177003e28ec5988c730016093c51187f9000635046aa8a851762073440a80971c3e373c644899516722efc24d8055058100b656b87bd068e334c5234011816e208c00a8cb1014231c40bb8ba1003e28ec5988c73001630dc0108c25049e288c3fc80031a8235545428bb1039a205404b806b004a009c0218dcf1772287450d896112c6177c41b8c89132a00bc02f88bf1672071c108890f123624645358ce1074e14e41c986490c622092001cd55001602dc65880a118e205dc5d0801f14762cc46398cdb14461fe40e68815104600846128c371772005405d803501a2286c29f8979002218c45f187bd106e317c04b80ad1c3e373c00181c700bd000e0018a1f190e1bcc1e3899516722efc12d40039436008429f897917c6005405d803501a223141e1804300ca32b432682770006286c010853f002a02ec01a80d112f223141e18065195a19343a7861300d600940138a2305be010c3db8535115e018c1f888d90c320ce2001c30d005a000c095402d808a015c0fe84450f4600b403386030199004600881c700bd004601089791436))) (q (q (ReplayFast.packedGroup 4 0x126c009800314460a9450f800709122f7c27082c31c1e291c04c82ff1b9e000415440138042373c00080c28023000c0028043008e099450f80a5162a071c0264007891201cc2098466800b000c016800508e6004c51182df01ba141400381c314a6208415885f30006030450f80a508ce0cc419986130cbe006c04d8120800f000c00280150182099412a828914460b7c2398013008e001c1ef8011000600b400280150182008c0e74011844a17ca003c003002600b40028015008e288c060802304ca095414482df01ba141423980110366074c00c80f10432073c2f940058006383c009802d0182011c6388265143e32145118d5505be0af4002803307d6030c61b8001002a02e41fd8a53196209fc0768181055a36446d38a21145a1fd4639816b055e08c42288007153210cc533801d151236bc66e8281052232243e48bb90279001e0018d5514460af46d387f502d600546588a1f1c1e010c0528e1f00921d240538027004a2254544818b0fe214aa002c0031aaa004c51182bd0ff2383c6a0802d1b9e00540068017000a000c0098d411aaa0054658804718e200b4511800d184a0e5c1ca8017180e28b463986e7190a288450f8dcf057a1fe40178e0f0182010c13280a5069a0d24265834714ce14ac542822917622e7c0038003060a) (ReplayFast.packedGroup 3 0x1fe4490846f18c208a403280010992010c70784510c26007c0278631032a004400180c10002132400a8a23000a32140238c7117e2005c65882a5001a30941cb8c07144214ac6aa8c5f003e065450f8265000e09fc309804f006a095403287f900ea26546c88c8901160f5c16e88bb12f21e4c546800b0db100466d78cdd050201546e780cf05ba00ec10f400980c6261a003c043143e02940e3804c8003000c3fa8da7144600546588c85008e31c40028bf11242208c50f8017186e0fec3b48c7308de3184008808b00fe01ec6c880a91a8200240b5883f054a00343fc8231060e30941cb8ac5144214ac5448daf19ba)) (q (ReplayFast.packedGroup 2 0x60018a23002a005c16f80010182099450f80a5000e095413f827d0512002c26684d308e610842358ad50c3e12b430980350b220f9c004400b800600145118a1f01820994003827f0fea0054658804717e2321463882a5001a005c6128397180e28842958d55186e0fec3b48c7319b602b462f800f1b4e) (ReplayFast.packedGroup 1 0x3000200543858a1c800328740018015002e288c15280051962011c5f88c71190a00340008a4b0f91))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a008a040000000a0004000000004000800004020000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a008a040000000a0004000000004000800004020000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008a040000000a0004000000004000800004020000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 86, 107, 122, 158, 173, 175, 206, 213, 215, 219, 229, 231, 234] 0x4a008a040000000a0004000000004000800004020000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
