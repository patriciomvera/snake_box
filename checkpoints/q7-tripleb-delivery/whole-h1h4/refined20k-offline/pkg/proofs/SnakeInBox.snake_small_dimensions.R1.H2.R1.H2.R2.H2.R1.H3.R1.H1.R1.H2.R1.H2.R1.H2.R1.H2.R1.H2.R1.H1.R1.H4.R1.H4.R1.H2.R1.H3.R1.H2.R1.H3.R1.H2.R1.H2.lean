import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a855)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de33c6584f)) (.fork (leaf 0x2022043c841) (leaf 0x120810))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2ac5382f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422744a81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762b45588b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x1b22e44c889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x6a054)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b448831) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232463889)) (.fork (leaf 0x1e61d439853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15229c52889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c66891)) (.fork (leaf 0x11e23445883) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2ec5689d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021e43b859) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15222414809)) (.fork (leaf 0x17e2f45d83b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x16224447889) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc59893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1822844e899) (leaf 0x110619430))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x18e31461883) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x10416f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1aa2744c895) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1722dc53897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x18624c41803) (leaf 0x121892))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1de2fc5782f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0xf21dc33837) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235464859)) (.fork (leaf 0x1b62744d893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762d459833) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846c8a1)) (.fork (leaf 0x1c22844f89d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x1d22c454889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1422644b889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x19a2444688b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc54831) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2b44e83d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c6384f)) (.fork (leaf 0x1021fc3783f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ba2744d895) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1541a815)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea35469895)) (.fork (leaf 0x340580a012223846010) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722d459835) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1c629c51883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x17a2ec568ab)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16a2744a893) (leaf 0x128820))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2944a835) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x12622c41803) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1de2bc5582f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x130830))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x15a29416825)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d42a835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2b4558a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646b899)) (.fork (leaf 0x17627c4e89b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45b899) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae35469853)) (.fork (leaf 0x15e2444788b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232462889)) (.fork (leaf 0xe618c29833) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1622a452889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x19626c45883) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14227c4d897) (leaf 0x106605262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822f45689d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be344678cb)) (.fork (leaf 0x1021f43a86d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda1341680d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1a224446889) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da394718c5)) (.fork (leaf 0x14e29451883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1c631c61883) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3646b897)) (.fork (leaf 0x13e2644b893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19224444809) (leaf 0xced96242))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822f45d89d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1dc39837) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1da2c45682d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1762744d81b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14620c11803)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4c821) (leaf 0x134838))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2023045e8a1) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762bc568ab) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1722644a889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x87)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744888d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xee1cc33863)) (.fork (leaf 0x1822fc5b8af) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e32c6384f)) (.fork (leaf 0x2022043f861) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1de2c45788f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762cc5589b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3646a855)) (.fork (leaf 0x16625c49883) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2cc52835) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea394628a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0x16a2644a893) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2d452835) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0x20220438841) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2bc5582f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746d89d)) (.fork (leaf 0x1422744681d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1a23346584d)) (.fork (leaf 0xea1cc2a835) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762bc5588b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13e2744d893) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x104159) (leaf 0x7506a)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d232463889)) (.fork (leaf 0x1e61dc39863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722a453889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee35c63897)) (.fork (leaf 0x16e27c4b893) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e29c4b837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x19623445883) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e638c59873)) (.fork (leaf 0x1822c4578ad) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1722d41c835)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3946686d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f63746d85b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e636c69893)) (.fork (leaf 0x14224446889) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844e891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1da394568a5)) (.fork (leaf 0x1a631461883) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021c437851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c69897)) (.fork (leaf 0x1aa2d44e895) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e2dc59897) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13224444809) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17a2744681d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xde1ac1782b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1dc39837) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239464869)) (.fork (leaf 0x17a2c45682d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1b62744d88b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x19e27c4788b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1822844f899) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2023045e8b9) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e334658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b22644b889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x85)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x19a2744688b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e22c457891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17e27c4d897) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x20238440861)) (.fork (leaf 0x1822fc5d8af) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be3446784f)) (.fork (leaf 0x2022043f87d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2c45788f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6985b)) (.fork (leaf 0x13a26c4681d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x16625449883) (leaf 0x12781e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2d459835) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1c62cc51883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1722dc5a8b3)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722dc59897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x18622c41803) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ba2744a88d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a23346284d)) (.fork (leaf 0xf21dc39867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1da2f4568ab) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2744d81b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x12589a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023846f8d9)) (.fork (leaf 0x14227c4e891) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1d22a452889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c234467851)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x123816))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822c4578a9) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x17e2844f897) (leaf 0x107607262))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xba15426845)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2c4578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1422744d895) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba1540e815)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba35469855)) (.fork (leaf 0x1a228448889) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722d4598a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15629c51883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1c632c61883) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e61d439863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ae2644b893) (leaf 0x129822))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x19226444809) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2b44682d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b627c4d893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12222408809)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x12223c46889) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762dc59833) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1c22844f891) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x202304588a1) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b63346588b)) (.fork (leaf 0xf21d439855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2b45582b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1722844c889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5d03a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234466891)) (.fork (leaf 0x19a2b44888d) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822c456891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x2023e440879)) (.fork (leaf 0x1822fc5789f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6584f)) (.fork (leaf 0x2022043e879) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17a2844e895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762cc5583b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235462855)) (.fork (leaf 0x16626c49883) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ea2d459835) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2b4548a5) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b23544a855)) (.fork (leaf 0x13a2644a893) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2d452895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e32c4784f)) (.fork (leaf 0x20220438861) (leaf 0x120890))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1de2fc578ab) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1422741081d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da344668cb)) (.fork (leaf 0xfa1d439835) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762bc558a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x72064)) (.fork (leaf 0x1822e45b899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be35c6785f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133836))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5789f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0xee1cc31853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1622a453889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x13623445883) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1622bc568a9) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee1cc1b833)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021e43b839) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x19222424809)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1a224447889) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62dc59833) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1c22844e899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x19631461883) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10a16f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x18628c41803) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1de2bc4782f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1622b45288d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x1762744d88b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e635469893)) (.fork (leaf 0x15e27c4788b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x202384688a1)) (.fork (leaf 0x14227c4e821) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ea3545a895)) (.fork (leaf 0x2023045f8a1) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d22e454889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1722644b889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c48851)) (.fork (leaf 0x15a2744688b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822c457891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3446788f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622bc5382f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a26c4a81d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec5583b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1aa34c4a855)) (.fork (leaf 0x12e25449883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2d4598a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1662ac51883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x17e2ec578ab)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae324638c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ca2b452825) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x14622c41803) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1d42a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b859)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc4c839) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x19e2444788b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762d4598a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14227c4e899) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc5789f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d232462889)) (.fork (leaf 0x1e61cc31853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c63867)) (.fork (leaf 0x1722a452889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12a824))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e470881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234467891)) (.fork (leaf 0x1962ac45883) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc56831) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x20230440841)) (.fork (leaf 0x17a2d45689d) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de344678cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2ec598ab) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x16228448889) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10f1b3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16629451883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1a632c61883) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1cc31853) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c53867)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c63897)) (.fork (leaf 0x16e2644b893) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2dc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x15226444809) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746689d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2b45282d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x17627c4d893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1101b9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69853)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1822844f891) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14227c4e89b)) (.fork (leaf 0x2023045c8a1) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e2b45588b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b22644a889) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x5b036)) (.fork (leaf 0x1722dc5a899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c234466891)) (.fork (leaf 0x19a2744888d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x2023c440871)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be33c6588f)) (.fork (leaf 0x2022043f841) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622bc4782f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422744a88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235462895)) (.fork (leaf 0x1a625c49883) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2cc4a835) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x114621440))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca35462845)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1aa2644a893) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17a2d44a835) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x20220430841) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10615d) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ea1d439835) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1762bc5582b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c64859)) (.fork (leaf 0x13e2744d88b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x79072)) (.fork (leaf 0x1722dc54839) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ae35469893)) (.fork (leaf 0x13e2444788b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2d459893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec5783f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0x1e61dc39853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1d22a453889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x19623c45883) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc56891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822f45a89d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x104a07) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1b627c4d81b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e634c49853)) (.fork (leaf 0x16224446889) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844e891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x19631c61883) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1d439863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1aa2744a815) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2cc53897) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15224444809) (leaf 0xce595242))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2744681d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10915f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822f45d8ad) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xee1cc33837) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x1da2c45688d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc598a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1c22844f899) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1be35c4f897)) (.fork (leaf 0x2023045e8b1) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e2b4558a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1422644a889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc48831) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xde1ac33863)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3446788f)) (.fork (leaf 0x2022043f879) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de2fc588af) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x17a2744d81d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1a625449883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2cc52895) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da394628a5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10616d) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16a2744c895) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x110a1f)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x14624c41803) (leaf 0x121812))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2544681d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21dc39837) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x1da2b45588d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x1762744d893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x19e27c4888f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846c8d1)) (.fork (leaf 0x1822844f89d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x17a2d44e895)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1e61cc29833) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1722c454889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13225c4a889) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e234467891)) (.fork (leaf 0x15a2444688b) (leaf 0x123896))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14227c4b81f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45689d) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6584f)) (.fork (leaf 0x1021fc3785f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1622bc5388f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2744d895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1aa34c62895)) (.fork (leaf 0x1a22c448889) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16629c51883) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1622bc568ab)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19231c62889)) (.fork (leaf 0xea1cc29833) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c71867)) (.fork (leaf 0x1ce2bc53827) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be35c698c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2dc53837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1922a444809) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xea1cc1a833)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x106a0b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x17627c4d88b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1322240c809)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x14224447889) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c48821) (leaf 0x110619268))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b22844c889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233448851)) (.fork (leaf 0x19a2b44e88d) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c6588f)) (.fork (leaf 0x2022043c861) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2844e895) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a895)) (.fork (leaf 0x1a626c49883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722d452835) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1f63cc5d8b3)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114618a831704fd11261fa890d085324ec14644239676115c20cc08303dd105e30c89e50bed0ece34f8beb0d3104061d98b4315aa104207fc0ff02020a2a20acba50e1510464008a4513fd102e46188c705110fde59d81f9171a07d21fac90903d224321f0c30d061209fa188c313062209fa177c2ef05ea0a2a1eccfdd1fd90c9e1938e3c87ab0c9c71d43c5864e38e21ddc3271c6d0ee61938e3485570aac6aa43b58556354a1d0c2ab1aa10e7e1558d4e873b0aac6a642bf857e351a1cdc2bf1a890e4615f8d42870f0afc6a04385857e34fa168c2d11a510e061688d2686ff0b44692437b85a2348a1bcc2d11a410dde0058d1886c30bac663435b85d633121a6c2eb19850d1e1758cc0868b039465242e185c232521a1c2e119250b9e1738c86863b0b9c64242bb98ee0c7415d8c6886830c74632412196660482022cb3300890cfe4038b42867b2b1c28a870a86772b9440d8a3286730d9c1aa43378d3e2f3434e43358c261a72198c6a30c06199a197c5db0bba2d4a196cb430ffe2914500432b8ffe29144194329852214344678500864f38c40008e32864b01bc0334023967e0b1c01182ce85d3199c5e1866485af327464f851685a334741498d1e857f34ec30f8d3c856b34ac5c48d2c855b355c31e8d588557352414b8d4a81cf342c6848b8319c1037606e8cf48017002c6828cf50552002c16182eb1a0a039c65b8cc719b2002c17580e51a0a039c6838ced19de338466a8cc5064a32d2154cccb17023332073ccf5195a2dd4657400b864e039c1758cc9058632ec1748cab05c2326c15682ab056a0afc16882a900163fac7f48c2a8017002c61c42a98552311a168c2d118a10afe15f8c5e856b0ad463742ab855631fa156c2d71919039e17582c301ca0b841738cdd19be33346638cb7197232bc6538c95190e0ca415d82ad18ce31a46318c5701ce3152194cc770b6631ca193c2eb058603946788cf319c20c8466c8cc719720c966528c9d16de327a190cce119962dec666431d863a314c1478c54863b0ab462b42eb997a0a5465f42c381ca0ba465440e585d60c7416182bb055a31e463d8c7318ce31a46318c5701ca315218ec2e719110bae1708c9685d30ba417382d719150ba61708c9885cf32040018c8285c3323c1488c9085af0aac1618c7c85570ad41558c6c856b0afc15a8c5c857f0b4415f8c4e85a30b4416b8fe91fce30a216bc00b186d0b461548c4485870aac15d8c6a85570ad41558c5a856b0afc15a8c4c857f0afc1618fe71fca309a161c00b18690afe1548c4285770aac1568c5885570ad41558c4a856b0ad415d8fe51fc6309215dc00b18650ad61548c40855b0aac62482ad056a3f847ef8c20856b002c61742ad855230f2155c2ab055a3f8c7f08c22855b002c61842ab987e0aa659b8c3a80172ccc616400980122f0400542a780122efc00542a580122ef400542a380122eec005429980122ed4005400780122eac0054005800a2d8c0034297800a2d840034295800a2d7c0034003800a2d74003400180022d6c001429380022d64001429180022d5c001428f80022d54001428d96722cd45a7428b966e2ccc5a64289966a2ce45a5427f96662cdc5a4427d80162cb4004427b80162cac00442779646002a13acb1f0015097658d800a84a32c54005424b9622002a123ca85001508de53e800a842b274c005421393a2002a108c9cf0015083e4e6800a841720c40034209905e001a103c82d000d07ae415800683d320a400341e7904e001a0f2c823000d078e410800683c3207c00341df8fda000a0e9c7eb000507263f3800283871f9400141c18fc6000a0dfc7dd001506ee3ed800a836b18cc00341998c62001a0c7c62f000d06263168006830f18ac00341858c52001a0c0c625000d05fe311800682fb1884003417b8bea000a0bbc5f3000505ce2f8800282df17bc001416b8bda000a0b4c5eb0005059e2f4800282cb150400341638a7e001a0b0c53b000d056629c8006829314dc003413f8a6a001a09ec533000d04ee2988006827314bc003413789fe000a09ac4fd000504ae27c8002824f13d4001412589e6000a08fc4ef000d046e2768006822f13ac003411589d2001a089c4e7000d043627280068217138c00340fd89c2001a07cc4df000d03c626e800681df12ac00140ed8952000a075c4a7000503a6252800281cf128c00140e58942000a071c007093e0012070c007093a001206fc0070936001206dc0070932001206ac007092e0012067c007092a0012066c00309260002065c00309220002064c003091e0002063c003091a0002062c00309160002061c00309120002060c009090e002a05ac0090902002a04cc00908fe002a04ac00908fa002a049c00908f6002a048c00908f2002a047c00908ee002a046c00908ea002a045c471001102262378008810f11a4004408588c6002203dc415001101ae1cf800880cb0e6c0044063854a0012030c27d0001017613d800080b709dc0044059827a0012027c1390009013609b80048073024c0024033811e0012013c08d000900960428004804701740024021804a000200fc02300010076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa3239ecb430412079c4ff47378a8e12cc25647358b5a1682392c61f0a5a1c940f747338e061c8e2a2854705110c1618288a3167d0f3e7b383cf1ed11c7e34c871b023e0a3238ecb4314023014501471b8d2a05fc34c4719860e0bf4145470f8f96185c34a41f983f22cea386cb4508020f8a384c447168510d621a8b468e0f158c3e185bc8e0b05f40c28696888f2b142238b468e07170434686ff8b9a0a3237bc0b3071e0d5a379c193032a09fa377cac113ae2aca376c0b306ad1b8e1f383eb16a1096e5a8825b03f607d236ec81b12611b465a283ef028e0f7207fc0ff051600ec06c46bf834e056c1308226814b065403340a18142029413f46bd87620ebc13f43ed87d20fb45a846b3917222fc14646a19006261c466869195822422347c90d180a243a346c5c1027616f2345c22904662ea43ca468993fa2d0a342c931094e249a341c1ef03ea013c2f3c1ff051517962f285e716a51a065238a431482291414685e10bc62d4a33fcf6714923da233dc28d0a0e10a44874677837e084c5a9467583ae2dac0ed467387ba2d1220fc41f044d10be59d842f084e07ba338c50b0b39126647284988a5f20ec14444df967614bc30e8ae708ea28ca251c5f1147900c634e8bc90d3500be4a6894705190086572813f1261007e00f8021005e2cfc26f8031094614f45a188028cdb363c6d2465b9bb2080c6ed45db8c6e12122eac5cf0ba217c22d8c9bb1301127e57288dd005b2064015c93117ae24aa010c02d005e00c4010801f051e00ac59f8b4709c61394265899f138617bc26c8535071e16c4293849f168515fe5a283a508020a8a0b4c12702d20a2229ac81b14ea129227acb45074a100c151418792622f64497402b89ea00ac59d802f167e00b40188021003e1f2c29581868a5f2cec3e585250dc214ba249c8190511061e59d8ae90c221ca439584930dc6061c11487b10946132a27ac02b051e000c4e38b3b0f9614ac59d857f0a6a13d22c7c5cf0d721f7a0b5ca37181228ea0b3c16b02cd15fe59d8ae9091e24b4493828d102a059427b872e8ae317fc2fb42a387b62d12118cf9705463e6207dcb09164900ae00f8021005a176c0178031051e00ac59f800301f62cfc2518639099616e433186a50d522cfc26c89c70f861524336828d101e196c53c85d51336269c2c784ab16a6238433840fb8946132c07d8605168503ee4e384d901f617542b8857f0bd6098413285c08057008400f802b0ce61ec432e82308ce700b40178b3f0062000c14784a3099619cc13082650b6214842938b430c0a17fc146847105121ffc41a88608ce7008400f802b0bd5176e3d087b10462197207dc9c70272176c07d85ea8ce32514498465b89b2271c3e185490cda0a34407865b094a04941c785328cdb04e40a485c88cbb2e84114465b851a11c44078899106a2d0c32bc5ff051100ae0178b3f005600c4277899e8cab04ec14644a7827e129a329c25f09d119467b38f69149e2944146458d90362b942c644e58f421392319c28d0ffa2442318c9b7090118be5568bff156518b61ab8bb106a518ae7628eda8c533cb414c8f2e8c433ee43104627976610da312c7331675188e408828c8a7714ec7e146218a763f02305ca4314822d4a2fac54b0b3d122e31b8619091517ce5838b248be32b8456c8b528bdf1f2c3e187d109d22cea2f6c439173e10c22ebc5d70b8517ae1158b9d044d17a63d085490b3d177659f81e103c6216a2edc5330b621f2c3e88b3b0322089a2ebcbc90b89175629e8b3f051a1ffc5a145bb96122b843e48b248b73198c0c286608b6f28d460f8a3889530584254828c89eb2cec27a86df091914fe572853e8b63272c26c84fa8a5f14bc59d45a78a8a14022cbc6050519163e4d4899106a91636273892689532cfc254820710b5161e407892e8b071b2c2fb457b888a10d227fcaef09fd12a60b084a88adf1a943548b528ab329ec1ed4541912e2f3444a453f9036249a29ecb3f10ba303442d453b9f7a0a947df45398c3a28ca29bc7cb0a5d13d659d84e715d213d229ac61709cd14ce26c84f88a631b9c37282888a5f2b9c27fc61d0e51139e46f84e689fb1aa435184ab091e0a3227dc5bd17b616fa27cc7c30a9216f227bc6e10dbe0a2227ac729124e1b8436f84f3902a0a22277c7a10a921672276c5510b3904de09b828889d726cc49744e98356089a0b3c1670cc1139e46e828889cb1ec40cf822889c7298c5a144e18d2a2fbc34b44df935226441ab42318f6208c226ec1630519132e3308bef0cbd124e2498b3a89572b6c5718b52895307a414644a784160a32252c88f181a2232251ca63168512864018ac113f9127e59f85ff051220d43fb885c893b11d419d449b91ca1b842a885008933238c14444978db62d1a232c2a508c912563058b4289271b6c24644919322155c2ce448f924e0794496448d96762ba4394448b85261b4c2fe85f689132b1c5554129967604a40fc4487847a067c11644858c321a52118c1910461120e40c8926890324bc605892c88ff06bc59d447d95ca2314493447b92722b7449444178c6e105a23cc8911812225223bcb4715623064556447593c6279414444719142226c146446f95ca2d1a236c3a508d3115c2184467935626d45a9446388b22bd459d4429926e10a2230c98913062d4a22ec36f06aa) (ReplayFast.packedGroup 6 0x3a3c3e8c77f1cf50e8672683a0873f392c1cf43919c920e423c8ce45070d1dfe1dc87d10f22390c3bf8e528f231e4473047d19cd639b2193ce13064d0dee708837a868f383c1a347939c160d0a1dcc85507721e4c70487d11c311e4e3c98e2690ab37cc429cddd10a3371c427cdb1109b368c425cd8d073b35e41c2c2ad1acd0de6687831c855b1e34156839d070a34bc6868378855b0ab46ad478d99ee1e266678ce285af318c16b43d998c20b5a1b0c3d906c21e247e9436186c23f6a1ecc3d90f1a1e247e8478d86c23f62118c2311f2a1e347c5423184623e7a3cfc79f1f261e347c4479f84623e723b6c76d1f221e347c3476d84623e6a1eac3d50f1e3caa1eac6291e6d0f161e2878f1e510f163148f3487770eec3c78f24877718a479843a187420eec3bf8e5a87771e4473443a19cd639d21cfc39f07421dfc72c43a18f22399a1cfce6b1ce50e461c8839f0efe395a1cfc7911cc90e467358e70870f0e1c1c8877f1ca90e463c88e62870f39ac7374327864e0e1c3e88e20870f1e4c717437b87aa0dec3e88e1e86f71e4c7164347878a0d1c3e88e1c868f1e4c715434387760d0c3e88e1a86871e4c714434186820e8404f8d3307210d061568d5e863b0c741cf838706f634c218ec2ad1ab90b5e1a3876d05ae0d0c18e83410f3d21264ee8b42908f3e3453b8f8e8fe3278430086d30bed06fe3de85c1037e1a5a22cc4590db91a0e3418b3a814b0a4404180a482330a4c0a8812f02311f5e000883f102e1fc23a9c36b0fad141e1b58ac10fad140614885070a011d2e351874a80cf0a4403680668e6f1a9c3a946ef8522025c04180668d030a3c39b4571852615c22f2c6ef168d03ee5208a430bca1a02004c00901f521162a786708be70a442d3449b8522126a2ddc0090b7511fe00485f283df2cec1e083c703dd10c65728b4715e22bbc23f84308657001419544178526105a236c46d168d0f6e1ed8b449087167c5e885a488d708a45c9822c854f0db415383eb08d510de21b8b46891727942454833886e2d1a418c431168d10e621c8b468e631cc459d472d8e5a2cea397c72f16751cae3958b3a905f00043f8482d93fe2d0a152c2a515fd20ae00288328a870a9c2354295852a150a140c001050113c600184f09053219459f482790c62cfa1d1c29302310a6614c83a28c6b0a5c31a48258522019a163c2c7167d208e147802880bf000c02f43dd87ba2d121efc3df168917de14985f683e707cc59d41f583ea2cea0f8c1f1167509e6003827883ef07dc59d42cf859e2cfa166c2cd167d0b261648b3e90430f8c5a2481f94022d0a406ca031685202642d8b3e900f28145a1480590ba2cfa3fdc2a716311fbe5568b468fbb002459244c595522d1a239c9fb1685111e5598b4688672abc5a343d195562d1a1e6c433168d0dfe1488500869b002423942e7879a0f445a842a99686298c2238688808301042628b3e813f0dfc04f8d131a12174c685409f8fba0d3467a82a9069a33d43ee809f05ce339c66783470eda0b5c1a1831d0f3e0d046308b6718c50aa66708ce505520b9a04fcccb013e33323f6c1910fd70984119402f9de600bc77a47e9816202b413f47e78f3a14542d0437586ea261c1ab47e5903611f22f4c4bf0bd11aae6c486ab1b1512862508b428fc7002423943358d460cd23f0c3b30e361a9c146479f8f3e31d21a6c34d19f91e2e3c58fb28fbf1e2c7d847dd869a33fa16bc2d719411db63b68cb08fb7200c4d089088fb3217c59f47d786de0dd459f880312211f5675082f71d451cfe6ec873f1bb51f4e779893d1de91f4670b82651c291f366f38de91bb2376c6e68ba71b891f1e75088a31d451ca63948b3a8f770d4c5bc835c85970b2c59f47b9967e0b3c5b282ca8f67114421d47ad88060f6a3a4c4710e920a323d3c0b3046517b609987bf167516a655f8abb16a515b649c893516a514de46288c908d311a45a344ad967607ec0fb448d87120d721bbc14b047608ba1adcb3b0a5612321a2c4b710b9099613287cd16750c861208228836306cc0d8827e85d714ac2de42d18bda2d1a161c61d0d290afe0a58228856b125433a42ab851e12b2072cb3b0c2a1ce439640dd8a6e2cea005c2b50f4e0aac15f82e11a720b441ad83450016039416182eb1a32342468d8ccb064203746668d0b0ada327a06ecca5197203746668d0b0b5232ba06eccc7196a331466d8ced01ba34021a2c34519aa0ddc0738ce886b70ddc073835b19da340c0058d1a8f4f0ab46b142b59aea35cc3d382b51ac91e9e1708d3507360ed41c0c2ad1ac10b861c087a7069a340c170835b19dd1e9e68b834d19fa33d468a8d0b170a34221a6c2e119d633a419082e785763342170c2bb068a335a15dc34d0f4e1eb417082e70f3e0aea3d6c2d719451e9e3b68cb28f3f31c426d8c728f27388c0038e248f2339740028e5e8f1f3c844e38f228f1b2d0c7c18a671f091e2e5a18faf088e3eb23c4cfcd054e3f3a1b0cfd500123f5a1adc34519b60d843b682c3196d0d161ad878905ae0d123c4c76d19691dfe727881d1ca11de60f78b3a8eeb376410b8dda8edb32b42968cae8ed73a6c7578eb11d423a8c74a8baf1d191d9e259859c8eab0a3414a828a8ea712e4334474b8c261a6a3a4c7fd10c91d0645287408e8b143c385474386e214442d047419156))) (q (q (ReplayFast.packedGroup 6 0x4542cd4b138a5613ea588c6a30c261a5a587c6a30c220cda3a4cb3f08e21d224e6c9cd16752bfe4eb87ee939b2b9c4e64afd8c3e0cda57dcae515b52be622b843a95ef1a8c3018331178e19a203fc07f00d12a5e12f8a9695eb1a8c1464a89924e2a24498813f05192bce3528698863b2ba415dc52b124d039e15d80e70639091e1238b5295c73a0474a433d8f560cf20c1cd890306362a56dc42900561204409852105192b6629382888d3b184c51d81990d392b5e49d852112592b4e7a58f5a95a30e041da47fd858618743fe4acd9b5e36da565cb3b0c221a740c78624958b2cec3088731031e1a720acc16502b22432087c10f051506a639781810e51058648881611211069e3fa882e833b069c0d4827e8337066c0ce827e912322446038892957f36243588d8a904f24c409f89268473091411c8b508bf317e42fb47fd81fa1a723a4c28d0e921ff45e3882695771a8c34f86970c7a1562559c607148e11ca4e6cb3b0e722732558c5f705112abe1468429101e24ca556ceeb1dfd01a60348824955714a41444aa99c7e0cfc7204a9782aa089a547c40110410a8615082809513203c4988207112d2a165428429125913a613084e8950f11c4146880f112d2a165ec852314952a0e1b5835495031984089866694ff2f8c3314a7d9e9e29ee7af8f6e94d321843c7853b10c60e0431083b485cf0b9c1454a5d8c12197a2dfc10b023616fa52bc73b051929561348b5094a718dc31d828894a336dc6e6426f84de2d12527cb45080627da29ac4d90a691376295892d091e13742e14a4d8a26244a516c9c11459292e214828d101e24c2516c52b09b216f2514c50906fd28761138b8f045912c625882aa942b2cec30887390e61284e2e38bd70b8128464018a0d900a04544144633889210a42898632941312ec2e685a2940b10a414687fd121d280e2e585210b8528065a3819f13ff11141e649fd90062b5448449f393e62d124fdc52706fd27e628a87ab0b3927de5a28155054527d62668699022e17024f9c15508120a8a4f8c23904a608b24f7cb3b0c3a14ac5778728938f1e844e349eb823604542cf49dd8b96143c2d049719686254c4b8474396861824533880c814f0dbc2e587428147028c053827e93ab29dc1ef49d3930a265430549d1967e0fbc01f82c6939f07cc5c581f4939b185439849cb8f36271e31c8794937b29dc1ef46479092191a4dcc50b0e6a17ca4dacac1168e1c240cb8434936312d415549af8c8a190c14446478c8e0f724d5c14704fd26a607d89530972210a4d3cb4316a6182c52d881e933b29bc354869893371a342e0811b12a5265e12f82329327223444881e30e3d18fe320863f0511263e25b82aa9173143456a88b8931b18fc2b848b9900622e24c1c5110b9616824bbc563131614442e587a10b4125c65a18807101a1ffc4b4c6070519259e40681eb0d11257e4ec89db051125763fb882e8e931d2459f495193b225424aac1a702311bce13f86f30231254e5228a4705192506053894092a31fe43eb426f87ba2e54410425984b209bc5a8494f850e0a024a6cb47088a069421a494b8f822cea4a3c1af035a09fa1d5c3ad075609fa4a1c9d71685250601a8157104524fe2ad837e922f277c4f0828891eb277c479c815105d077e0e481df146522e64c3890890f722e417bc2f7167d217e7a48f5c90bb3d247ac43bb9e7a3c641dd485b9dee3c2242bcecf1dd121567678ee290a73a9c75e485186863a42427ce7d1d211e4e73e8e968f231e4c3c8484d9bbe37d2425cddf1bf51f461ca8dc88f1b36cc6e4478b9b66373a1c2c3851b49014e0298d808f1335a46c0477f80a635ea3adcd691af51d563aa885f1dc91d563aa885d1da11d561dc885b1d7d0ee61c388571d510e1e1a187d11d250d0e3aa8343070e0ee472347558efe39fa1a1c5a70686215470645a78b1e214c6fb458f89fa21446f044fd872a213c6e54395872a21346da439d8d4a1a9c27e4395870a212c6d3425b973e110c59d843f04b50e16192839d1b210c9602983851af90ab6148801306220c92029c379055a35aa014c28f00a600a2003c7a9000e163a183c9c307290bf618388a911660bf43aa45838c86276c14986190c02160a22fc8df0a120a4436a85270b4d0e66587875a872f0e641cb412388be048a15dc2bb10f50c7615d8cf9063a1e34688437985760de43c48cfa846308c43c5486584622192430c86110c923b67b18f7491cf3d947b948e39ec63dca46dcf431ea922fe7a18f52917b3c441ea48bb9de23c12458ceef1e0922b67788f02914b3bbc78148a39d8a3b72450cec71db5227e74e8eb2913b3a7c759489b9d3e3ad244ac3a11d110c9e70083269117380c19348899bae37aa443cdd71bd922166d68dbe8017002c6ce487f8016366a43dccf906f10aee43d82bb19a521ee6678ce686c33f1c1b043b59f8a0d821cdcfc71f950e067e28fca813f027c6c24341813e360a005c09f0016361a170c3411ad9027e43d8381076a0e6c04f82e11a6d21ee1a08d7090f30d046b743619f920d8229dcfbb0a751e2e7d5878a90cb3ea43c547df9f4e1f7a431cfa50fbd08c67c0823090c33dfc118479f9efa1e7a3c7cf7b0f3d1db67bc876c87ab3c7c1ea43c59e3a0f12314cf1b0c521e3c79346298c523cca42fcecd10bb3aec42dcea510af) (ReplayFast.packedGroup 6 0x2d1257fcaff168d2e865d08b46991715243db85cf0b8123d646e88f4927f1b34286893e87c729dc1f1441188222d0a156c00d05591a062698680965323645e348bd91521c6445988bc87a73d9c7b483cf07a52c9e0f3820716522c9a4a8c8cb12a11df60d0863d0efa089a3c4c3d90f11126e28585290935312e6258b3a96c32d8459d4c898c3e18740fc8c8784c22cea642cae5088d320e1d383a904fd3206055882498ff1efc4d7879498fb2d1c35e83cc98f72a0456d4bdf961a2f7a63cc2a5165931de35e828098eb200c59f4c73968e23145728afe98e32b9423b4c6f874e0a7a636cf0d078931ae26c869498d302e41d54c5398a62d0a633c8c70a4e1202632c0551045318e11f823516a131861d5829e98bf2314574892c98bb02e413f4c5b897e13041634c59871a0d7262bc8c5168d315605480d898a7254c303882c98a318042fb4c4f948a204c51b45f38a1617ca626c6a70d35312e13083f68d3f045c07c869e9893067c11e81d8988f0e3c1af4c45816e2092621c0ab015e09fa620c791117d0c1673c8e8086030c041828b50977b20fc4208c3a939f3bec314cbbd1e1618a201cc9cf167500ce019803903b130fe00e8019167609843414c3d8b422f0c2d14af58d4e2bd261dc6d90dae0a2261cc199051930de56787fa860b3a841828ea286033a8c7508301175f1f1c59f485b9d422ebc75143bb90b60eea297c83d0a5d30d64dd85bc9867262c4c0472d8e5e2fa43964c238aa214243638c2298632cec6e1873f185f37346f14a7d977629f22f3c1fd0bcd30b61858445087530ae054846a98532d1c22b8197086d309e59d8b350352137227fc4ff1675309646a88d90511308e46c852906fd30865a18ac3170130660ae800d006a30623e6cde90f9a370c6e64c1f93ae254c51d4c1d95ca179260cc27f0142208a60bc4d7182b18ec606c4b305550f4e1e98b509813264425f859e8d0318ec3404bad967e0b2c5d682c8831b24f4232418b831606345a846a197763d3a06bc0770d41034e06b80d303a915ae288828c8ad315ac2b48288980326cc4934bfb8db62fde5748ab497eb142c3fc828897e31f043944bdd97ba2d0a5f5ca3d17d628da5f1cb431582275c5ee4bdf8d9e2b1c55a4bdd905a2f944034bdb903220ba5b9cb3b03ee2dcc0f94bd194ea0cea36ec9b30db904de4eb8ae5156903b607681d3026d2f3e7468eab1d5a1f1c73c884e979b20a4506820705192f1e2ae89fa95e71ef457946ff8b961bfa5e0c5c117aa1712082c4d90b81040e081810516a12d665a1860914ce19824e5c7c313952d5e53383de94d315342d0494d968e29a41d8894d0d7929a65a38445106610e40d18310929b0c444a648bd852e0a3243ccb291215211e4238a688f232d5c45e43bb96b22d5c1dd476d908e1db2314cb570c510f661ec887886872aa43c842d787b22aa416b83431d2d0e4655483908b1f0f6416b858f1bf50e7e554839e912b2aa444a434187b20d02170c3d905c1014e16b83d900a5027e1ec809e870f0f6455482d7070d214616b83d9155221423e8c3d905ae1f4227ec3d905ae13f23aac2d715520f643aa43b985ae0f6455483b91d791dfe16b83d90efd169e1ec82d70b4d2efe16b83d90b1e37d21c2c3d905ae0e12192c3d905ae0c921bcc3d905ae0de2073c3d905ae039a1cac3d905ae0e546e7488580162212430c84710c108c6423823090cb211c432479f908e1e7a3c7c8470f1d236e5ac88da917f2d6445f43c596ae0f121eacb571e260f525decb591e7d2eee5ac8f4084e3153c2a9828882a7116c1ff839304e20d32099c1330745053e0a7815304fd2ede0ad815d04fd2ed632d8de69767036c2668702973b1cdc25c86a717392ec61468953102228e20efc6d70db21efc30e81df051226bc07582c2975729dc1514ba9902e069a5d2c90b180224325d0cae715ff2b0457f4b9f8cd22e765f2866285fb3a8417e8ea2972b2d14204815705452cae4c58b2a9727136453a888c80772cfc17a803b05992e3e291892a88d708f42354b8b96762b9c30e87309713342c2e98d08970f332c2a68ccc970b254c4eb816a9707125430481dc9703275c4a9880c90170a34405868496b7245c5ad828896f7055412f822e96f320041464b7589661eac3304b6f84c2026c1164b6d85ae0f6419286ab0cd92dae1f7814b16cf0f745db83de96cb0b24179c2f105e62d4203cc07700f22422263c4c7095e0aaa5b1c7d51d2a39dc7404b618e562fd43944b5f82d6206c3058a7114652d7641a883905112d6e5a18ac116ab1fe4344487f938626cc316400b87b221fc5ad8d7703062d540054b5b8682002a0c1c1831ac92d6679c88491e750f6669584951a590b5e16b84c107b12d5e78b89a51e292d56170809e969f052c4c7c40107c915862b084d3131d2d360548a829697158426982aa96930dac1af4b418aba15841444b3d840e078c4944b3983d207844984b37840e078c4984b358b8603e42de4b338b9a04542d14b318b9a12ec5048b2f979e167a596c5cf0ba22d4a595c51512112ca65e88910964f081c0f3890a964b0a3426787029647172c28f85c28097007c02588228a4b14942f94b21903628fa58fc155163b099c2f54a6594ca2d0a58dca630c12132a3ecc7d903ce201214fc29f05012c662678b12962f00dc4114b158236)) (q (ReplayFast.packedGroup 6 0x1244114439968e10e45d183cc9b6b2bc465c4b7f86aa2dfc1ae4043934a010a6d9c38f01660d4a0dac613036a350a6d8c613148e350a6d3c0b108a1295e39c8a569b4b269416340b1806e02c40144da3806e01426d0c7e906a5367e2a489c114062c924e8c181036a28e21dccb3f06de27421c3cd8f1b222e1c1c388531b320ee26cec65b1b85366e6f28daf0f1908361068b509397354c4e5484b90960d1a2a1c68d0a85353e4018d4e9b33216c7464d979f6a2bc47db4d919d6e232475c47cd9ba61f325e2c5a1178a16926c7cd9f034236826c6cb4507de09ba5dacb3b1b8a37445da4ce9909233a26c3c0a906de0d52699c0e101b6204c5f5895316850bd67b58ee71eb63bec699403d807a0bd45d64d8592e6258c4884d838d423d7a6c0c83f10820a226bec0e101b6254c5a14d7b89820b1a6bccb43148a201a4d5c14d135535d642683429ae705bc14440438086167260bc5551082305a6b8cb43148a2f720f1c1e304122faa102cdd9040a376a6b7c261016628726b6c2610296090404d82329ad707941058bea9ad3204c5f5820b0055359e1f883de9ac70a24612882e9ac30c641a94d5f970e33d45c483249abb179c0fc4379970e0de268ccdb91b9a34620f5c1e103d62faa44cc4d9138222626adcc8f1d3135664cf8515120d355e6f887809aab145c0ea4d538d961b341444c13920e304c4854d519a9a2d121bccb8906f1353e4c389108ac320f42b04d4d8296352e1f783de9a9305544cb4bf590f22fd43474d4784ca1dbc2f54d458f621d944444d439472302c51d4d4182a2055c2284d3f87120d941ab4d3d829a051c2284d3b92a634e6302871c93df2cec3e589ee9a6f08ec0cf82be99470d8c65147199d421c647514d35868e378c6fc4d338c523d2a5fccbf9098934be4c58d2e9a6306441174d2f8a2a244a696c5151a590d1e554834686872aa41a1437b95520dea445caa911150c9e5548326870f2aa41c34851955221421dccaa9077134b6563890897f32fe42234d2b956e2cb2694c25f044d014605880511045264e059854d1459150e4dd8992888311042a14bf791ae2fda53ec99f097e1672450cb47158e23143f7476b9d023a6c3b5889b1d86228476b88a51dd6310477f88e318da29f44234489968e23342444d278a921e743ca4acd9bce1f3439f8acc9a4b134c6694c4d89a23132691c46308ae28d2690c3f10e392dde5a283ef02960f72532cb7b16ee2a5a47dc8fb18362992562cb3b15962f6456246c19b121b046c54d1f901e24dc0c34d1d9b6e14546d74d1b89b21f0c38d48b39d4222cc7514d198cb6378a68bc3f108e530e65408c390ccd28b63e58a2c9a2b110c2a148fb91fe23ec2394d139082135c4464a6591fe23ec34443f187e2299459f4d119466306c51a4d0f89a222cc4474d0d802e00442284d07927604e4496485d9ed63db433f8f4710b9341656081369a072d145478b910afd281606d80e11409340656b8a4a99ff1e5c3d18b5299fb294c34d4cfb8c321272217c52d085d33e626886a70d3121b6436871e99ef1a94354846699e700141464cf1961a1b3c4e544af8d4e12bc5cf4cef967609840fa804f0ef133b6296847c99d710a465285230901075e0ed81d70f62145c2ce4ce98c7a19ca673c5270b7933965868531026d338e3d88265045d337e2248511194915ae2b58448994f24dc6534cdd968a0fbc0a5867299b7031406486370bfe185c6684c3f810230fa0fdc20103f62d4266cc6d5065107de30f81f699af1474280412d967607f40968b7299ab1b4c36a82888c07180c39c86a30c69326e13287bf090d260e64d8bc313052aa670387b11c09027e554809f173235fa04fc09f1b2d2e666c48d8b173235da669c5531361334648b8ab095070c2c5414ccf968618244018473199b306c3444ccb948e254c2888448999308ec059814b0fd9177e08b828c8bb317642ef828c998f29dc151419383260ea40994cc594ee100451d4cc38a56309a4a5c265046617ac0c8894a998314ac59a429d853a0a0265fc83d096132f65a3831113fd2a3e1d28a8e8ab7156c2af82889977142c1bf4cb9924e30444944cb7938626cc1ae465d84ca136434c422b8cba08aa65ac90d174a0dc61b88b3e9967136464e49978322265a658c8dd090532be4708338995b1f4c77d4cab8d4618143334ca980ee0752653c80110f13296214828d102624c2651c36d16a1328611e80a90451327e1b3835c993b1f2c1614c9b8a22172c2d14b7996862b044a98b8117c618145bc43a7874e0ea462e4c9993822c4a5b8c1db16e2077258fc0b3163d2e9e25985a4911308a45be822e910f22244438dd91bb637446e28ba71b85325e35e8830992b2d0c56186889927261c46689808293167c0a4859c985308f40cf823297fb06ac5b74bbb8e122b0461445db94ea176a5b2cb4707a22ff422348db8236042c2e248bf967e1b8c5b247918f22236a1eac3d511b50e461ea88be868f0d1c1c843418682365a554c09f1b31236e5dd88da87432eec7a8439f873e2aa41d08e8a99230e7c7434c8f873e3a121e2cf0f0789317605b8c5c98a703546294c61802a31825c0cb8116852d6e5ad8b42978f08f40548155132d1436460850d178d2f7e4668bde991b1fe45a14b5987de2d622b0c63b0ac12ece06a8bb2975320d45d44b6b96d6) (ReplayFast.packedGroup 6 0x33926b6c8490ce5325e64b8b46990f1b3c6434d4d93b237aa479c8c311e5351671f8b46807b00f459f4d25835635b268ccd4d168928160718a0491f723ec5a14cf18c8a3492547ca8f168931862b18cf098a7037c6294bc78022318232ec25f0cb90fce0c88bc6849b0fcc1264c31834235124c6c6d713b6186c4c64121892a04821cdc39b1861213668c8c30868721341a14e8f9382136444c8d1b0d1a11c2745cb3b0db214a43df84fe9d1313342e044c9834a01b40ea44b1899212c2377c06d0ddd3a1e185836b06a92fc659d852b17e13a16523860f1a8539fe14d82809b47118c65c40a580e2029261bc9a3186d2efe5df83428287050c6d14e7d8f4a1e643054e2988c638a23efcb3b15de1efc3ef47958f7e1b0c3ca4e3795d638da021c043059539ee6f1884a87370e6c68c42f985f2179a73bc6291df63b7c7734e4b8852254c725828c9ceb14c46824e7388b226d26eec0db1bb939c61468e6f800a179a2c7c30b06710d1e2c783469cdb254c51e4d31847634c2735c5510aaa0a22734c23b033e08ba14ac521052935be0c88d6e9baf1bfc6eb87029ccf066451a4e65914a3bac6208eff18da398e7ab8b431e8a19fc3f64e619276243a72fc66d0f1538f606f8e3c9a5f2b54697484d8fa2196c4264e5d8616327a568c4d30d291db63c7876d15a1396e29385d69c97204c400882a9b932cec577852b0f961f7e30e8b608c433ab46e445c79d02392a1cdce551bc50d8626685c6846308c43b6853b0fbe0e6c31083609cb332ec14440e597aa039272bc11701f21a5a72ac73f1b8939367268342902329144088a3c908f0b4c423496992d21c72729c25f0e49394607180db01c22ec2727c3a11ebd3936591884c91533a8475188b311512f3e40b8b928643133c5e0410d821a1672050c0a10641216e6e4885b179d392e74a851a8337095c0cd82329c9330c432d8de29c8f1c2421b476b991e1daa6fecdfd06f539165a38351016e02e41d582d0849b0db41264d939b2636a228dceab1b91140628d8500865f0cbc4a942f985f207ea721c75b0cd9068e0d181a504fd149636c852497372e6c0f84e418eda3dbc3c78ad09c1b19b46dc4df98f8631aa591c66d0f19147e28f8b229b373aac6e48ed2997f254c51c4c319b72370c6188dcd1b352da66fc8346963b19b46dc8dcc89132d1c66a8488908f211c59f42cd967e328c17982cc94f710fc21a424d849a345249fc34b058d211e1678b690599169e2d383428fdb238c3508a7b108d104e11d819f1c19103e0598b1c84f31efc587410f8d461814332410984f2042408743838a42120201ac0351045093e12783831a290e5e04d823d0fd90c1e2648cbe81130a2403dc527127d01ae044807b05aa01ac2078307072e104a71fc44f10a710fc41947f5909e214a363c7f517b507860f281e112211b1636286c7051138f606784290a4218c271dc93b174938e61ab862d1969016e113805b045138de3e287dc990f06843648c87044d1d563aa87d3077538d6040828a9c67187c0fc4e3184c202cc1134e2f8972173442145f78c2e17da716cc63046538ae4e18a849a0327046804e298a5a32e23f0c335051a13343f04e278e6e0a32712c9c31c0d388e409802a9c43095411a822e9c3f1bfc4214e1d9006241a5c7c93b171d383e36c8e0e95bb2b745a94e1b816613a270cc6a70972198a6f9cd771be5043608685a09c2f068436d8229047538561c5836306ad384e4d2898b06a938464c5859c9c1f14a465d4e0d84ce1e9a6f9c77f1be5382e21485110d1d38264608a84824f049c1444e07934a262c1ab48f38ff223ca4fec51513f938162938cb89c0731044714e018c3e12541d14dfb848e2cea6fbc813148a28f26fac19116f52b4611887df15a134164628d049be71aac33649c5938a1f726f7c0db1649149628585249bdb2d0c06a80df0c0e2e026bccb43100235e26f5c7f9102e20ba6f4cca70ad51ade3fc89088d631ac435b828c823b04740c94de18ff223d26efcae508ae111a5e5c7c31b3d2c8e07080df0dfe171c5e58b229bbb1bfc5d984cd1baf2f5c2e34dd589920a226e7c953147a05ac40886150519372e29681f89b831bfc2d046998ff2354a089c1130d3136b607c81170d31369630a816a93ff2d1c18589fe978b2f146d285a082b30fd40ac828c9b2f1ec44214049803e0122428c85110a5166e07c859a936313544d84d918ff22caa454c8a90519363e59f8ca316a20b3c035835e970f328c389c38b06bd091e40d8b86842b085412347118e261c445194ad18a7618845684b8793822db62958aef197121767ab8f5b10b9218e43186208ed736446cb876a9553363c5c38b6c908f365c42348539b22214a16bcd8f170e2aa416b458f970e363c2c748a39b22228a315cd910c55014e5c3805290a32e1c6c788508fa32e1c6c787d089fb2e1c6c784fc8eab36446c78b8715521d523bfcb870efd169e5c38d8f0b4d2efe5c38d8f177d0e165c38d8f07090c965c3832481cf2e1c073466d9b1e19b21cacd8f170e0e52442cd8f1109002e6c7800b1b5a370229dcd970a7518866cb86209b9336447604dab9b1e36aa6d4cd8f1b51130e6c88ec28087130c59f8043059d130e4cf84c30b3927f64cf89fc962b2c544474dc7938213544464dbf962a10a414681e7121d2e8e40d8a3c8093)))) (q (q (q (ReplayFast.packedGroup 6 0x35045ab897710921af44e08735892610a41478b430902319c29089531c961c742ff828910de2f6a249cb430c0a291c40f431b892624ca0a3c52b0852204c577893280c32624030898b168615243d08e2f028e0cfc20488c1136e1cd459d819712820c6c4248bdd136a118c56d8605103e2d5c0aa431b96860cfc77982d106363ab4231847319bd1cd64db88c113162d0c2a487a11c5e0cfc2958525128212044c68aef0852120c3028289096613bc47f88fb17ba21247794061848e262459d8b4313e60ec40308c931092102439a8b5702a91cd65a185490f4238bc19f89c11a721edc3e487351686260c49d852113462664240860b11d62f7239ac95317ba207c4da860508c60a347258adb167a23c447587349a732d0c2a487a11c5e280c4a98bdd103e26d42ff860508c62b6c20588f111d612cc277487b90f6392a4d3c38d06ad2626123898891ef14ac59a8aef16862b5c47b498996760fca47bc9531a7213723b8c36f06be069403688250a5a23043188935126e24e471e8c4713860a445a1856316763bf43db87c9134e17fc302828d11ee26244c08bdb0ee2352a77ecb43166a254c5ee89b508c63bf26a5c4c7051126265a185ff1b0123de5a1898911ee352a4d3cb43134e29845a189a7159e1a2277ec81b19713bee29389269a97182c5ee4c2f92a62f72197ca4114860cba191c1451a950c6e191831b079911ce302847287d730bc5b4424f87d6093a77cc5ff0d113bde3e082ea9deb11d45ed42b981360ae2779ca6710412fde36d891717ed17e630785f89b4318f4151497788122e542df82a2863f2a644934147828e0c7c19f8b4317c625062ab87a112ee38bc4a9431f828e1e8419f831f08562d0c2a48be3148e38bc4a98983134a0d744e188c515f50c7e0a387a108120a8c31e8d410a9220841f88145067e38bc5a18ac112820c7a649c38f1b4125065a180df01c6181461c84728b7f054413f431f867e23142148879063e0d74572846193862b6a0a3c33f118a051c59f836f057a16fc5868b43158227cc424806108560ec421686bd17ba028c5688067148e0d7c5208a430a5a270c2b1863108fa24d42148a0b1a0a2cd42dd875d0f6e11843058a610ff520161c486e28b7f051c59f836f13e6018421583b101460d5215ec05512810ae60aa82671851051e15c88c51686298c0a38849094217fc5608b0d026e1b9c4d9852f0ac6324a0a3cb430572231419f840910420af45318ac1130e2c3409b86e70dca14bc4028147096e39d215cc409057210ac6a082a28573231419f87bb13860e3c1f98b3b15d21b6c29587c103522b5c2478c27051a159425e85bf06aa0ae44d0880914c62d0a753cea71ead2ea64f18ba89bc7378c1bd4bed947a2fb451c4a5781aa181c52b476b86f61daa6acc953105930466088d5897a73abc261473f9aea1cfc5e94ef18f8e39e263ac0b304ce1df2438cc751009219e401886690532cfc41b887110513bbe3c6851b10962b8a774c36f16fd12d659f899f096a14f26eecddd05193a4e1f08e928d6b10a435a856c9dcb09942f54ee3968e1b244504ee1906e2dac59f4c3589b230d276ec92d180e24aa76dc1a10d9e20c2543c471150d189659d87bf0d86189276cc21703193b2e1d883af1d953b5e0cb8c2c8a6b270429a4ed195aa38ea767c81b13822e4a72ac84b1caa0d1a766c7c30c8626bc2ad8ce699a7135c66949ab93560f72765cc5d1a6d38ee2898e3a979b05845e689109d8f257c51f4c9d81d603bc64e4ec581aa37722d8c5630b613b0e77d83c49d83317432945438f8626ec2a14ad1813a311a50bc7c315a11a5e50b86969d7f324474c4a8789a2224a312cb3b0c221ce43124a4d92762932448c471150e13444484ebd85221af275dc14b11453ae64d78ab08207110c0814eb795ca118c2bd4e618fd2311a489c5111cc11b1e288893b1225051e4ec86c6823b051c08e4e659b56130c7324eb58512257c300868896fb052c69b8b7d1cd10b0e4d782c3051106be0d7846c8587135c3df82c29d671fe45ed4a578d86295c3854ead8e122b041e64ba3816e02e435e8b76876b2b945d1438187020ed271fc61d1c7d3aae3098a349b5b204c6884d0b8a162422684cd1b17952fde5868ac117ed2f666d889b71a8637745018952942b36b414646258c4a2f6450a45d99a16176468446ad8d5a1abc5a943619b5a0d826aacd550d1d3aa66038b8e9aab1c246aa4bb993fe2ee42bd4ea787820edc4184ea597720f3274fc0e70eb53a767578da89d2f0c2c749c36716fd11a622884688af70c2c2bd45c78b8e3b4a0ecc953164101de222807703b1040e21f810290a711344294e9184a612b2724c4d90f963262209c141082538fe577881b1a211e2e6d78db70f163922707ceed1dfd08c67b5823097a736bc27e8d751b3a2efa497cbd3121d1a0e49d892e85ff113421f843685f307ec17f82f88103007404086829bff2dcc0f9852d0a651dd606f80cf0ad5153e2a78e0e841b37646ed8775041937ae7b38a491ed11ac66c486b11b15336e22883529833181c31a49b19072151c4d848a3833e328244ac0cd0dbe336a445c011001e30621cfc88b073d0c9e193839e8a77222c44a43818a760e02261c4c3114536ae2618ed89b53130c76b4341868236aa04fc09f1b550dee6ff837a9b2b36546d44ce591ae) (ReplayFast.packedGroup 6 0x3040fd8b350f6e1f2414c860917060ad4124843f05e50a6e1b78ad10f720bbc14b84290f862cd214cc3f11a422a043d1860a84bb2bac4e24259835e0af45a1880313e621241d783b10d7a028c2288255048e1dc212ac0a31e35092e59a84dc846f0ec44bb41af96862cfc5318803133e12fc29e41a981460d52088cb430c0a291c38e41098c723862060c19716862124404816d12a6106c6028ad50e3a124c73882b4817f34ec72540bd84aa295204ec7c111ed021e4608ac91272353a03cc9d91d65015602a8b4717fe31cc5a140578d4e199202ac40903522c145858be112f625944ba805710920ec45a180791a820d442288b57051e01544118eb3098221c415e87a11a72211432b871c80f3015c5a181a912ea25945f08409010e015c5a183b1075e017403c83f114c62cfc3dc82d91e2101e602b83b1075e028c5a18849035225d44b2896f12f601e41c78cdf10362d2459f80611006124c2148bcd030e24c47818b3a80f306a44bd897500ae21245a18eb312ca38f41238b3b1012018403c82bd1d7a18fa03cc057035225ec4b28b4300c20af435e829108120c8c1d883af014621244b78be1098e019c3b8852d0ff22cd4144875f00f1021e0438b5702a9021e42487a11c5e260c1238809167501e62ff8a8080c3284459f405783522c345828b0b17c225ec4b7896512ea102412e80791b421e841518145010e2d0c12580bd12ee35040a88b951042018402b838f1cc20ac4176881d034602741e64061852210246d08be10f422d0c12582a3028a097433b8983086220240308ada817b10246d082a3028a1e845a18d4100ba000415084ef167610e404ec70905a211142318ca70ad624c43ba86b8810f2cfc53e84bf181214442dc86630fb2177a03cc1a9161a25ec4b7896512ea102412e82a300f2021c4bb8d4115a20dbc04e8b43167e200c41482d11c52019a043cd4115a20dbc5a1805d05422cfc4018a0d167e200c1a282d108c632e456d852712be124a03ccb43035210241518d4102a20514410825d1b4225d44b2896f12f62f845858b05161a017433b84390e1238f42398079069e028c00082a1035e350402e815101460a0414d82a107ce0dbc21c80870e121ec43cb82d1032e10fc23184550056042449a893d01820bc414c860b017a02fc0888b83059a200c68b41af835e131c54085ff05120b442938da2835f1d8c23182d080f310240d4897b12ca25d46d0825d054605145868d4112de19dc21c805d104238f4239836f17c20d7c1c4838d00f21e840d783e70872021c08441af92ee0a44218895f098e2b6c25985b880f306a420482a31a8225ec4b289751b4209740a28b0d12de19dc21c805d104238f4239836f06be0e341c483e7010e1c245f08b0b160a091c0b684c700f210244108439010e017415181af0f2e1d7c59a82d1032e10fc0fd852d08c6096403381f912ee187c150823680f32a042ff82d1032e10fc0fd846316a209245c1806d00f225dc3fc82a10d751d8e0158adb0d7324d430286670d723c32084c43905a2065c21f81fb08c62d4412c824905420a0414d8cb90a5a14ac08481f88d77381414444738e122cfc4018a0d088a254c2398bcc8cef05145f08b0b160a2c3459d87c10a56170c59a82d108c624b461384dd12721d8c30286670d7619da292caef171d13be3d08aef1dfa2e3c25985b91c9621d4675425d87e22082125c409022e051415141a993e6212478c87a10a9238bc5a183b1075e10240d483191a8211445ab805511d2210c260882318b906a64f98849074a3c6412587a10a9238bc5a18409035213bc45b880916ae05520d4c24b0f4215247178b4316761f04577898d0a56097477c852512a60c8c25486050c2a06a451b872b0ef620640c78289096619a2474cb430b9605b460289c10e6922de49d8521014e3c3a404cb4312a605b438e89b50c0a118c25444ef968610240948b5702a904a65a1825d0bfe1e842a48e2f02521c74475898312a512a62148e23051909763d085491c5e2d0c20584b31086172c4a9825d17ba23bc47484ee84bb23c447584ee84971e842a48e2f16862cfc5318803133e12fc53e8493130617a44048e1f095205b42e785d10bba22dc564824b11e22d4c12e802a9e333c641f94ccf95aa333a78dc2bd08b93c661238b3a9e2f2cec61d8bf09df3029c56b89c306b92f1e2a487a10b72387a2cbc52b167506be5e381af02ad05b65a18953101a35e42cb4129968635e40948605148e2032094c5491686387c14684b31306102c4748ef8821304a40b6810885e70bcc37182ce9c3f1e8470f4f1594c618242504ccf9686298c6674f13933e12fc29e41118bce04440fd4a3382aa0f9202eca3300ba30745a14a3380ba2d1c5ff8c73168510661368418846f00ac51b8a33046e15b260ecb47118a30726e5c00311b6179c6e54345967e20f41a24a4d91822932666cccd1a2d3c46051836f06bd3c3e1ae89c309013c365408667194a06640c786bb0ada24be1528b528b7f18cc214892e8113102c044415782ae16fa785c6bd07c93c261d288529e0b3ddc3c74f0388c626d277ec98d0a9e0a2208bc4b91086045c5cf4d39935203ec2888c3c99bf0dbc7304989889e1b8a033c1a500cd23fe229844d0dc501862dc84b312bd0176030831900ba2d0c4c485490f4238bc19f8409062e)) (q (ReplayFast.packedGroup 6 0x1af40d88017000202a44b180470ace30f42e6896b06a225cc41b8ee1167e2d0c01283f111f6081c40e8993167606ac57c845708da1c246168de90d4618141748a5313f6149c18f402586a22d0c59f80b701722d1435e801710420f74547821d04320884012833f050e1a42012ca77167e136405b80b90d7a02a42b38c3d0b960d441a5820718b60b3c40e83c3077e167444789930f5622f459d8025008923ee19f82871212067c75646919d5a242212cc23f04b11756054804712f6258c4b9856716862d1c61e85d4888f0cfc143869083632d0c49f80b7168a2edc05480b3008e159c05c8351036202e405b893f0e122d145db80a912c6011c2b38c3d0b9617344bd897313ae111c5a286bd10ea2de2223cae5088d06c65a386bd0362325c23188fb054629dc4b18c3d145a1c244b1897313fe0fd430986fe945b206c6884a118f4223c24fbc80d1c0228ea49fc0b9168a02dc1a8893f034231f462e829313ed04865308abd024117564eb85cb0b9a2b040b68a6113ae172c2e68ac10bca05b452d85d493ef25ac4208d81025616324b3c6050c6925065398b2c927f317414980471652360247dc457145a2cea387c9d71909192e3d0810c8c93172c61e460d96720a3215dcaef057515f655e8d2a8507181417441dd95922b3c5a941898c92192c2ce417b95ea0cda093cbb70545048e572893082431ebc3fd40638b9604e42e24047968a02dc05c897b008e1af460e8b42808f25cc4bd8841106e2cfc28585151b02048441f8a530a222d1428b835116ee049c0bd8b43008e3ab41f882e915ea2004031896713c227fa090c1a1033e0a6c5a14063968a345c1058d84808f2d0c1498c5d106e2cfc5bb80b309b225ac1a889730ace20841ee8a77043a0864110870f1d5a2cec0228283050e329c3878b3b15ea1a6c30f860d051a1bfc25c8dcb09e1011653b8c5d167e02a405c8351069624fc16782810046316c02282dd00c6207402385e7111e048c0ee88bd003604820bdc50b1b0217fc5a14127824e142c0bd4127906e2cfc420883f12f625ac4b9857d01522d0c5608d8d04de0fc41a885670a1614445ad8917024e348455a8ae702da25040c4457d84de0fc41a88973168e0b4423188fb0db9062659d81f11c5d049e28883f11686068409381771d5a34844b382e9031230e414687b10f4215f407e8df5163e2f0459d417b9b0217fc5a1412782f6049a4c4c7b10f4208b248fc6ff123d17ee30685fb1d711c7e27d85210e3d07c63d88df4804f03844974025804e00940f8498188ae3b5a4bbc6051701247e48f89210b8925764758c38925f1bfc14685210b890676130819d044d24b61f78bac91ef2bbc2918cb891e71e8431c8b9c91e318e465548eb96861824561896691d3357459d48b98d9e22de56187ee8d6711544c44151968a05441d883da840f31dc13f41e583ca081c44744178bfe105a17bc0cf01aa1acc17b489994ce2d0a43acb4507e20f72438c1eb105520a63558d92901318f41ee47e39aee35943558e42833308f4222819f195106260cc818905d11f662318ae910611f5e3fb8bda8ac315843d1c48b05111e5e4c88b308f1706840d584768ef729d444c4771968e1b245738476860729d4688429d85060a7217dc9b3030d0be64d9853e83ff26dc24140438f72010a0fec1fd03fe0be417d830305151d8e10182a48933182464a407d88ea0a2424c87d680d301f4034406180c20a3209bcac3026d18063678289122e180475c413791ae04da199c7b50f8a15b203acd0f085100ce03a803306651d7e13f814f18c91cd66db8bb51ba62b32363c61f0c3a1de235dca751c7d1ae628a898b0b410e6e2038b4486b3270c4db835886e326841b8439586f20f646bf8d931b720e541cd82f289430fbc1f884a1167d19de31c8af68cd712fc531866a8cdb3d147324663933e1b1a0becb4301aa291c0be8b848bbf254c19784cf0b810fa61f483de8b530ff41ef451d96ba23ca0bec17d105913be27e8e5489bb37145df44c793821484499447380a209fa225c99f108910e628e837e8863233c45c441b902e2572038c00d062201c441243d198ba067469443c9903636d21a7c81b138222320dbc1c7036e22221a3c5a9125d0d1611e819116dd0bce1bc83d91afe364c3ad866d0f1636bc27e83471b3a212a178c3ef169d0bbe2318457167614ac12542ed93860e3c50142d9976e0e5a166c4bd173d0af66678b42856b2cfc531887085372d1c560829a856305541ef42a78f86271a14dc91707a10a661c684550fc501562288c9280772d0c01d8055183909ce5a188011ae1096622582a684ab0e241af42498dfe30f211bc62b1149068e4d98d81130104a65308c3680772d0c01d8549048e1e842048e2f138208dc42483b102522d5c0aa41298252068a11bc40913ed06be2858c3c834704442148b3b16861204290828d1012200439a845081830f247ab409d968617fc4ed868880ff2cec0cb844f040207d2033c013002e08da02ec273069900ee0d78b4308120dbc15e89f310920ebc1d886bd08a20954051829115a223042b189b7007618f431f8b570ff202743b8403b93e606bc1d783b104aa230415e84510d7a028c033852d0c6224d4788838d071238f44db856306de2b4403681a31092017412c803b0772093c5a18247167601fc14d83f107ce) (ReplayFast.packedGroup 6 0x6c42008c6b1796270426c880f0a66267450981e5111e14b4392857d165a08241fb8af10ec5079e112827b07b629dc31c82cf04f62d142b289930d5e089431c83db14ee2cec111821f080202cc5a18bcb13821f0c15384d9101e14cc635899d1426223c392820903ce2bc43ee8b370afa2a8c5ee42cf95ca2d0c4eb8811016634220d8c0b30d5e2d0c2b289d715ca105c4388df701661abc13d8b43044a088c2b2828d1bae06c426982890002206462e8d110c3e19bc16783a292271444401899f1226241c4648eac912f30fc59d410b8216225a55bc9d7102129ae5a28401054529564db82ba92e3038406d8971168a0fc433949fb938626dc72e491f8e122e6a48ac613142d23664ed89b310361a4c4af8d811b8d1abe357827b044a159405984d90f86245450946af81c609ec5a186af015202cc4e08a7511b2276c4ec895f168a13547668d09172e2cfc4fd4915968a18e43e180e301be1564527818e91b329d46d88b428d5f02cc4e085270a651a4e46c8efa8bbf2d1c22b862688d311a45a34285850a39fa13dcb4504f60ebc1d88c5c84fb0a242978a5484f702cc5a286af10922d0c111821f0aca2d1c53587810eee2c0c58483a7168e2b944e0891f140609f413d8a43156e177c5af87ef0c3e1a4c58985bd167614b448a876303f129ae5a18c1c923f27042828a030bbe29ac596869314250a5628882948d5f2d143578b47075e0ec462e46af97821ddc3c28b45074e21245a1856515ca2c0c58480b9016e02cc35e8bc5123e184c438809709b21aba48fcb45074e21245e8487195ca139c2698a131bae247c07d81e31ad621c25e2cbc10eee1e1428c4bc1968a2d0c05c80b70d7a3072490c92117d51abe7628ae514260ecc2e5895317d6204c1468db10d5e29cc2be481f900e2f9c40f4bbf88122d5a5dcc7c31d89247e409891e90971f4432d884a8bbf27042ef83b48a8713642a142cf892a0ba2165c2cf134a0b2a3dcc41d17890b2e16584c10f72167a5d6cb3b0db62fc2594c50916512ea625f8660852b172c49d829497372bc45748832942b206c5758a711479063e68d8a14830b06140c7870a972f0a245ae872c972b18f41514b91967e0fbc01e4b8f8d1a170408d828c8bef294c2fb4b83867e2d0c4a989d710592dbe20483de969f270477b4b17829a2c5a1e5c3cb1ead2cd61468af502161a6a598cf13167d2c6e44c8ccc95ef12fc58d4acd899a1a9c1d9429984c6101414c4abd9382206c413892708e2149c5ae877a95672d1c5788aef106606ac59d4a878a4624ec4994a3595de206c51a41ff8a562bbc0ff4a7d93862db2533c289102a358a52fcb45076209ba17dc429101e230417d4a5787e219ca52acc250fad1ff659d84ff0a462bbc30e8ac50ffa0a344a98813147d28ee44a8288945b0ff42038b5094530ec422841f38a5a14ac0f949fb818e363413783f10c7e12cc5e341a796ba069a155c4d71082155431d84b3055525de4bb828c8b2f099412f85970b7926861138d29134127265cd87789343099464c8b3a893312645a1498193ae2d0a49fc8b7168523ee291893b15d223147548c5e91a32d1c752843490cf267c25f8a6310cd1fee31f86608fb7267c5678a5f0f4a1fea395c03b16890ea65a283a905451a266a084f48a33136453a84848a0b29c44e485ba883b13042d242499316142c124437f8a0a14641bf413f82ca04fc39542c7996a0cfc16342b5819e037c21488c5121504962a589b70bad028e20e88c507620ebc0518b4315820e942158125106e0ad2092ca8303520d4c3ed89c30a061f94572881b024a0a2430c8302883b10ac21683b1075e028c14786bd083a209429689c10fc91076147806d0d790ad615a841d085a21245a1880315820af4531868900da12540ea823c856b0ec41d780a3168610b4215827f051e231447d836f13422d0c15a836b13422d0c4018ac102c2234247dc8fb176e08f411448fb86aa2c3420d8e7491a32d0c53184bd16f10be629682f8917b1ec43ce822886830d046c4809f05c235945cb8d8a89df13bc17944739d6a2d0a0cdc23503350e561d28980870b0e141ca415782ae11ca436c0d5150d214e0718a56908f032c77a41f190d621b20d2c7a103e101c60d280708837276420d47d793b21f5a158c2b11689019e0338b44854f152415347759e122d1a396c64519a50c8e1918b448af715ec5a346ef97722d1a348cab3168518be4298b46875b29cc71b42ff85fe2d1a0d6c0e10ee901ae53b806a82670eb40d681328c4f2d1c31388308bab1cb459d40978c5e2d1a034c09700d1153e3d781288a0723445d44195832a1bba231c8c70a9d01ee463807a887332145a341718c3e05c434d43bf91ca28a21a5c953051a204c5f5431f850e211c4a741b18a0610e2023cb4505462e4441040459686275c5618970804b02dc05c8b450baa1af40d88963008e0d444b98b43004a23ec41b8b3e804b0d2c01280a9008e159c05b80b90baa06c400b8351168a081c40e8963187a17342e58b4312a61af4022870908760f3423189d717d501165a28207103a258c61e85cd0b962d0c4a986bd008a0c7c4eb8c2d08c62faa022c963187a17342e5897307ea1bfc5a28207103a2d0c4a9861300890d2e0cf85d4863f1af465e42218a4e257a022ca75060616dc2318c96804b02dc05c8b450baa))) (q (q (ReplayFast.packedGroup 6 0xfa61f48b44826304c42f6470f8e1e2d1a1bfc55d06fd0bee07182fa93c32b94559459784ce165a436c0cf10d9211e5d18b44815b231c66b40a5815a029241cc0c7108d17065fc8b4681ef136c13280f70b8117ee4f085fa8d2726dc349441b906a106a03cc8c300f11cb641c872c8d1b1a340c7483b965209f23ebc83b11aa1f5a3b8c9d70ee12e3e4438b8e992b0c245db4bc584822f120e8c1d101fd0c9e6fe8326971f2e3c1934c8581ce0f62301cb3b1b8a196c3014c778e760a522e9c52d0ba60492321c81b024513f632184fc8a3310fc10b81da89fb1f0c28c44dd8c421aac1a1430d89fa1372052c30d0149244e5ae891298cb29d46264071802601c262fc61917a1314e40d8827194a36fc447859b81e2166a035c06b059130fe5cf80f107652a261b783568e7f042c54442b594ea33e419a828c827323141468429056a04e449544dd8e7e137261cc42b06a90d36203834c986f215c6564c3394ea0b0a498cac11685140e281828882c32b043fc816088b7116c1a6450d99aa14320afc15502be24c2613cad51c3900b6461802c9827241c60989a506b90ee619f88030771211e06684e7108d1986020803f0cc11da65a18ad50ed12c2e5858b4698132d1c0cf843698072d0c56189d7008a0a346018c52911b134c3e18a128217042c4464891906e2242597c84907b500864e1858d1036139c010485b90b6146a568c8e1168d159e2b38557044d17f6009800d07c20ce22fbc2890bfa17da093c1271689282e30e8302909f0e9421d46218a3618846cc884e93eb0dbc56846178c86349a00fc01f04fd0d6e59d87cb0c2e0d6a45cc69d13ea0a3234bcae5117113de5058696898b2ba427b84c48b472cbc2d14c059686298c0884921924624825f4ccf917d23132600c7b10f3608b2313c0ab014903be5788ae50c4d03ae07780eb076529761f883ef16861eac52e47478e8e080c59d4bf1863223141e64be79eee2d145a381971f4611b47314b0b874a177a3e4ca410ad9097653887c9161609724e2c7c316162bac4e243e987f60fa24e2ca7313892f1e26684f08b9313642e4483d907a33c2223c44716852f160a5822a978335dc355884c971f1cd46fe4b5f829e34a2386c8990e192d5607480ef0cc9131e49d84c696a721246d84b3d934a0d5259bccfb00f913ae29684ea91cb0fe41ff8b5086ff23941bf4b139be61e32251c60b09451a566b38b448bdb187c2f68694960b20646b14aa389662e7a51bc81b14ea344a44ec81b1801226e44d889d1b323a623bdc81b0ef5274e4dd88171b022232498ca7519651d6e1bc875a8b9327042e448538f3a145456a88529253050c66d47ff96861ffc522881e92273a5c59f4871918230ca426cd7f1b25207e40f8b42835f262c2a881ae905323146ef45fb818a032406686e50bf5203e42483a517d51f8e6d9831500a91f6e037882488cb2d44524846481af145c06b477795ca231455a4773829602cc70b8cc9167517d637f85f48ed7094c1318b508ed32d0c4ec8b548ec729dc68c4761832208f411646af91822442336c6a709e1180e6e88de68b771ef43e78b528b631844301457d968e06ac2ef42eb8f960baa2b2c84907b912d65a286bd13e50ef66d7865b0b4d0cbe067832e87072c143ed432f81aa37ba167c2cf16890cae40184b4859f1024191427b909229dc1db8a3c844b212430f83bd146d088e4a98bec8443291c30985b68413254c1978e88836302cc357827b1686089410481b115ca2eac55b8d9f0ede1ddc68241b184f6293c0d84209836209ec5278b4704f606c44f989c10d5e2d0c112856510362eac110830b063214d459f8d8d065608241c1422184f608940d889f30b622eac1ee899304460b3c05486af0aca20c42dd8b4313e6206c59d8edf1f463c1c67a80e707b2027c0058b8919c2014c4148dbd110e2ed44e08e8d1eee2d146e28d8d1aca0cac3d08aa9005e15f442680e106f622a41cf889f09b212944478e790442323c07780e91d322d647578daf0cda196c77745bb8a6a2cfa1c1c42907060a322d8c27b036227cc767422193822bc42be881104422cf22bec9c1051a14841e442cf84f606c44f986af168608941118351004a0a8c5278a77069e133c16789c1161a235c2dd89d715ca16c41da881113a61edc6cf42cf859e20c2195c4cf0656223c3b98761022a047c5cf432b81b6133c5c7888e859f206c4db8af111822a2210fc5210b86058c49441e7936e1f0c7678c3509b2210441f85271d9a146414441b1816606c45a3899316761abc13d8b430446079c2ef8457106614dc3848ca71795079e13d81b1044627fc5a1867f1eae35dc1a0800b19ea039c1ec8d7f105236f44438993176a079c73c853b167e1abc2b287c31d8a00bc5c481b11f463ddc6e28b3b04f63d14764821f1e0e02a45bb8ce11dbe35943f186ab109a212c3b5421f936e230450182090519079e0f3822304f606c44ff41e784462d0c13d86af0aca1f0c76284291226079a104c813194e10a43848ab31261079e3578b4308e2392a0d8c1b1167e1abc10486af04f6089405981e6841302cc3e18b4313ae2b946cf81e3902635ac0f1832a83cf2d145358bcb138213644078559094906c60f3822504f60f6c53b8b4513262cec3578b430446087c2b287810f0a1ddc3b48b03161202cc5bb8b9d10ea) (ReplayFast.packedGroup 6 0x2cfc4f188170002297c137842d08560e9403e81bf035306a454b41bf8a92141442187990f4a128a0d4ca6516f602ec6cb410984ca1f0411340dd902e2b9c511407d86de06a2004ca7509b201f400481a10356037459d8bd50c3a1382004c8c5138204241328a7509b200245e781c109c2286c5f1407d80120e9422b83c11676187446e807c8213042429689c10a7d042653a84d90d8e04243e584e082131b1c00483a503de01f653a84d913c6205c24f8ae513822c841058b95104e2bd434d4009818e033400481bf0386139c06380cb019a01f4059881713c629d420d8b3b03560984000882f106a1b2c59f8b7715ca2f4430f8613021202cc59d82611b0e10bc6474109931204244e08e130a7e0f14629852d09a2145c4478c8113d62edc2a484e8821306ac05982611312109c18b8725176e24ac2748875021210a20e1c1c303822d0c6a6441b95ce14e21e2ca75024614fc5e883b50c26129a108cae51a0106fe5a18a7513c60ed429a8b3f102e29d411080cb09b21b6406384df000229140df80a91b0e06ac18b8bcb176e23d20dfca4509ba2b0446287f910f22e247bb8ec91aee002c67a8c85171e299c443881714162ed400485351cf214ec0658a7509b21b6459f8dc5044219fc78380c709be3a340008ce1037e0c5c4d589c108522f2c6b2888f0d8222cc08a811f1be20e1444f8bb71bfa3afc31583dd1d3a29741e241bf99c2291426e88c5019629d426c86d9001214d459f8e79037e270c1ae89a508362dda0dfc4dd158223143fc8879102e29d426c888f042233845208a45001214d459f8e790442031c26f800103562ddc20d8e13134615340df8a450dfe153405b81b11336175c5db82650cfa129c11787b1022d06fe66b81bf0be1106e67a8c85171e299c40b8a0b176a37145c48d770efe293c6e68d650d561f441bd8e8d018e29d426f83851d7e3b247408e9518be002c443853b113618ac7bb87f9044219fc06584d90db23c1c0b088a9173237c469683c5870a3a0474a8f571b5e0ef432d885b1da63bb445d87f510ae30dc3aa8f01078a18a41ea83a11e9a238c20d44dd819629d426c86d9001214d459f88170442031c26f89e300020c2c2c7836706ba270c5e7888f03a615342ec8a4513361bfc13287c30bae02dc42381ab176e08bc3d88ed715e2148418184dd1015176606384df13b23b5a26ec67d17390fae4628d4c8013032c53a800909b21b6440b8b43044219fc1d889e3000223745728ecf0a6a20440e08f7718ba35dc0058cf5190a2e3c53388871686282c5da8e790a76176459f8f071b8a2cec7a2842b1eae3a342c783551d920dc41b78ac10fa6131c670890911521ac46968bcb0efe347444f8daf1be23b2c59189390c56196c6088d651aea3a0475f83870eaa1e4c1f584dd115a3b4c6208eed186e238c77f83c50c521a847a5841b9ebe21747204009902e2d0c5058b3b0762109421689e300022f4466d8849168a0e9453a80c717a20ed42158425085a0ec45a1861314ea2064000800911ba2b9441f89b30e7d00263f488dd08362cfc30e8b3b15ca29d440c80cd0a92163c774835506a600841b889c312a62b043f28bf509a21c9449a888f04ca27ac0048e7c99b7310c13084e90d8e020c5db4a0b95ce282a66bc8170605334e0678d070891333e21f884e91eb08f411447f78fee23d2666cb3b1c6a23a2346c4d90d1a04125d7c5490e050f961f783e48e331c645d74cbd97a632d42614cbb9d3a317c65acd991d2932ce0a5823b0465234e4698d0a992315244c14ba9881228ca5ccc7c30c721f82554c2650f86089a527c6ab1c19289e3048b42944b298c5d4437986f2364c6ca8b990eb5288e2958cac943f02cc1338226942f26cc39f49d995e2115c51e46b5948e254c21485130d6924e672f8d3515521de632d8c908ecf33d45c4877e8e43270c4db8a888d07148434146b595aa242a356c9390d5a1ad221bc645142d107e13887a10ecd057e5a287211676057c42489d7168e0a8c1e087211676293c0cf89d7168e288c51389db143e27644248831086e14a44c9895f1866107c26b826509c11c864eb8b471092293c511852d144e287c22b81ab10620c5418b8127078e149c4af84d709c209943908778929306c4119494594ce2ed2152c2a5129225141464a23944a288c4e08cb8995b270465c4af78f562bda654c75b164522464d98890994b1d1c31a4c998aa232ea648cdc3164526ae5a283ef13550ede43a83b70d29304659d8dc50cb637346f1451d8a3a0a221f5ce79167e3a7462f82fd1d2a1aac1028e811c1a0faa2a1c5630a85039e0738d931b2a2e6474f4b8f990a2f024fec80315aa30444fe4885910a2e3a647ca89138632e2193c9d314ce221c5da832680a732140294c5f9d6236a25fcceb11b55130e75884c297473abc6d5489b9922226a5b4cc911d352c6e647889a9567323c74d437b9bca0dea554cde516d10d061a08dbc80170d04005409f813e36ea533c09f1b79274e04f800a8f1b2aa43c64789955236e21bcc3790f110f661bc83d881cf039c3c4484b87e229dc4104385870a212a489cb1b16850c7e18f8b3e82fb037c0be46cb9b02244a30bc6cb0c2d13162628b468bef1b142fb46d9819a274a161c6d90dae0b0a4f2cd8114cd069e06681a68493157412444ef870a13ba2f6c9e518bd)) (q (ReplayFast.packedGroup 6 0x38c45438dcd1a6a08b46b2863d02ba2edc75f87c70f6208d4355875b07c2320c4a788a505760d7c3ee838b060a0f4c5568b4315823ddc3318e791e8a0e440798ed51dce3b0c4b480c107960be445740f39b5e1d6c15d8b3b1d1a1fd40798ea103fa0fda331c83714c6200c4338cab0cc611c25e7c49b112a28ee51d8d811bc12ed65a18b31967e200c5318b30974709944c44b999eee3c1c7a2840296cf1f0c2a48b471c923b142e4881b1676254c0cb8eb7101e27fa5b1ce491675224640d89b3146e29d421a83cd15e221241818db10c32309424988270e7e23cc68788911b021064148803718f92cd640d8a7513662d1c0cf89ff1d6e212418184930c323092597c5ff14492c162a487c30b9314842e585c895c31aac59148e79e96257454089bb11cd2b762b7833695b32d1c0cf89ff1c3602941d78bb6956713642f68a750556032c2c641e589b229d40f280cb0c6e1632555c11b0b4926ee33f8f6e83cb235c4dd84d914ea2b9440d80cb0b1a18640f247d189b208ec72483b51b622cec522822b1a621bfc2a6826514250796447874b0c86209c0f28b34870f3a343e88386950f064471880a5192a2dfa540c67f0d4128ee60b8a3a80c713642a589bb00c51bb61c586ec8c932c4438142bf84760afa031c0630c9129c64e787d294cb187453a84d90f96138252fc4d109c1293e1ec8bc08bef305c2fb4433968e2ba42194a1786822ed2219c8c50865116e1c6845a8b53218c1c043a18a4e0e822aecb4507ce16a21d0c55d19b108c66c18f6f0f1e22b44e78c411e960e847ad823091eb26dc6604147936e23040a348d595de285a17ac2f50f3d060e0c1837883ff23540ff479f8f3e039e47a80e693c7360c33f89e294672d046a544a782aa129a2c3c9370b0d0ff61fe8a32942f206c4d98a868fef230450b430597460c143fb47c797a632f4182c7c70609197e08a865e93c7238c4f14a0b991a27924dec8ad1c1e26f2066c81b0199060e0c1884c81cf233c1c0405381ce060c0294403914a2ab4620840293c724ac7b789e3070116364e08ad90b19239e43088e693d7102c55749e38f1e233a4e9cf4b1269227e746889f1de22c6a4e4c815063926f66208c6d12d3238c6c188611ede239e1c0878f10c50e861d088e692bb0e847b046a18d42239a49ac6a11ec124b67768f0091633bac458488793a6221a005c00b110d21867d0886090cb3e8443248639f42218a495cfa310c123d67d18864919f3e8c43143c590920f1236ccb0505111ab606f8cd28d1324d4356442d885a2cea1dfc551077d185e3e186168197032c36c46418d122d120d3c0cb034d154e2a9864091770c244a748b3919e3262457c9c9167522ae5b38b44914318f4597437f8daa0dfa17dc0db05f5224e31e89bc84f309e43f6478986f21e22434c9c10791014e0298d9290bb18ac456458b8b1603da252c9c10949144e49d85131da2309c4648b3c90a32124151465f823e197a41cc95d0e851b064478c0f11251a465408c208c83190460640dd87620372030cb43167e200c56a86950d821a44030481796862b546bc895312d1201e40089068fef2e8c65a8bf88fdb3a3475f87a48b5b16b42f947dd9d063a5442d47d19de221423a3cddb0e8e37623d6c0e101c622a234bcb4713ae1a5a3d2ce9d1de21372360c2a30d2a21243ff408989a60222201cc6d1f461fb207ec6c104dd03c607e80f1173d0f9620183a507c91e66227843a80fb01f4555858c87cb05141f2479388523b723aecb4715ca2282310c6211da51d560bf8e668c5306ac314420f9b8a083c59d46cb8902116439246c184f60f7a33ecb4315aa1fe45ee46778362163a314c25f036208ca2ecc6cf161a04da29cce0d182111a65a383a508d109de13b8adc8a37005c74941078a362fe202fc10700bd008640c8021196113ae1b38e6084f33afc13c44dd9d021372107ce0d041d137e7068e5e8927209c73640f981f2124a26ecb691975129e5a283a50f59128e4248d8c892703c42d2445393b63142217cdf1036110b60d58cee81032cec00c8080883f20d43fb4419925a2cfa1f5c0c5018e107a1e2c3a5197e2d0a1e0c30b06ce311a166c42909d50aee59d8dc50cb6393213cce9d16c6317a107cdcd0cb634d2105c453089a2d420faca6319562bd4166828c83df2b3425441d388322cea0e1c2650f7e07d20e0c3511e0d06fe7408ab282c3358471c41399a7a2d9a094c63904f104663cd8676801300245a140dd801e251c08c40cd93820aea03ec00916850086107892a801304e41d2842b0252037459d89510012278c40b80cd118a2b94010835d134a05844a9807d1479033609c842b0ff204a44a881bf106a2cfc560836706ba270c06641bf8ff220e209cc7f90252037459d800913c6205c13783f109262b045bc827302723b5c5788521195904e6572813883533a0c3c940cd93c6031c066858d0a42254c5ee4021818e033401087f90252254c5f1412994ea06a203eca7114ee278c40b8001019623140d387f9167e05445f181bf025201f42158d41175504a60d2854913522c0c09441bf82aa3b020d4c5cd0972270400483eb12a2037459d81a9102e133c44741a9958220d459f81c103a6278c43488af1156047c0df83f107de201c52181970352070c67f8b0915c21f743ae8ab4838718e45cf41bf906a) (ReplayFast.packedGroup 6 0x69e031805f17fe062c5528a99168a29d42a48009103628f42988b430f42153c259884301f626fc1d641a38dca1b9c20f8b9683172d0c031805f17fe307208ecd650d5632a2040cb97102a069a03ec5571316068a02fc05f13ae2d0a02fc06300be02045a1811d11e618e4598807d01663a5c0a6cac1118a329c572881b04620ad470389c3104d047659d8b45199102066398b4280fb155c58689c680bf2cec5a2806304ca1f145f987b516862b0410888c5032e01f41ca8457023a2c345818a950102017c4798231133229d440d860b147e184c3928792823b2d0c560877681032b0459f872d133e200c43c88d30ada147452c85fb0a7a12ec6f4405f96762d1408e819708ae020409683a502a609341f7804711560f8c1fc8d3d029a2dfc4278363087e096c472852d010612b476e89ab0c3e0f0c344829d0d36081c14584db056e0abc0c5805e80fb23143da87c514ea2b9468283b516062904305856d00fa26b422c421198e62d0a0f0c7dd1da503ce1ca8ca681832cec0c88e9080fb2314132833b06661c9476e4063968a01f45a180631c921dcc5be88c5174101f659d806302960644718807d018214d459f40c180c6052c5a183ef16d6159444987d080fb01f40318b431676052c0c88e3109b234c41328ac10182052c1f78b6b0aca0f7c53b87d081832cfc4cf88031362234c53a84850a05018e1088e4900fa3b2467083d91b5e027c52787351be237f46db8d771aca1d6c35589390fda3a345a18211171233d418687dd1da6371459d865b070e215c49680631e0e31b4442889f0c563ddc7a287d3115a273c1ea8f4b12ba2a044dd876d06560eec76f885480c72cec0c8821109b22d0c59880c1158201f4466898b12fe25bc4bd8c1700c6078421980d500061734717832f049217143d88265122e14b411784f30c7a056c1a88c5d000228cc07983f7074e0a742f3443380fa2d0c56088cd131603044bd896f03c20844031828d0c0a16b44eb843312a618f469088aa8b5b233426c8a7512a2184c21981e5183e294c54985ad035d084610880b30a822d0c1088ae914ea275c30e8b2111f6254a2a0c4d10c3a31942a0863d1dc9150653a861d09c113ce11389890c7a045a0f0c1e1164e1502108cb4316760644108443389b229d43a58623172508c66f48a7513ae184c11841e594ea2c42079c1e514ea1d2c07941e58c323192060cb4503ca2d0c5608e4901821dcc5be843281832d0c4eb807d16862b044628ca703ca39244c98b31179e23ec57a8e150a9e225457486bb16ca2ad40cf83a50dc213cc5a181e5158223145748ab50dc22d9403e899311f6329c18b8d0d176e351c00480c089e727047098353072613cc31e880900b61b8c47f8cce89e71c141328715131232e455184f28e0b2c3c19b8de90e2e13445f48b9d1dba267453c87a90ad91286551828888fb056c1d441e583ca2d12195cf4b10be19fc7b541e588fa079459d819116862b0403e8cc902960afc1bb854d074e099426c8559118a329c4e08dd709f61c1438d852710122dac43a84a1167e0cac48b447d88fa2d122a8c15d017217aa23ec07d16860794598855113822b044628ca709b229d44eb8439001211f413285db16221cca23ec07d16862b044628ca710362cec0f28ae5098e2bd44eb8439001220a453a89c109b2064423e85270e4a33f22a8cb3b032202cc13086bf118a38c411689890c7a057411a823f173a2b044eb84390aa211440888e131bd115460a983a508a22be4779843f07f22e1c472423190362b946658a3e83cb2d145a181e513ae29d459d8cc902961f420f2cf45168619fc03e8ec919c20f646d7809f149e1cd46f88dfd1676196c6db8dc51b9a34d43f68191110a227c3158e8d1aee3594355875b05761f747698b8903ca3c1c1088cf5070e215c4968c6d1eae1f4c7bb82308423136453a8e310c7a1d2c10841e5982e0792108c0b304c223144c48b9d0421124e631825704590f2e651871318c501f603e8b4485f313643a58d0081e718645d840c194a60ad203ecce107b236bc04f8a4f1be2221439a8dfd113e3a346db8d771dbe1f4c462807d19ea392426c8b8913822cec6e2877f15c2196c6e68e7b1aea3afc3e38e83114a3a5442d8305155a03cc03e8e4916760e540608c1703c9030676f807d1c922cec6f88ce11b5e33d46e28d7717121dfc570865b1aea1f4c74683d9013e293c39a8dfd1b6e373473d8ebf110a227c3e388a51d063a5442d8305155a03047838c6d07aa2d0c5b58d650d560e1c76a8ee7139e3ddc7a288e681e73d5c5598a7515ca206c29a81231e0e223c59f88f9120631b41ea8f7716863d144eb867f092625a4599854d0b1d03065988b4280fb231406085ed15ca03cc0cf800905f23a5c4d9898b0dba28dc481807d0512154459d82611366206c5728a75016626245a1810d04b10be629a8b3e84b3275c24940f38182206c5728a75118a03cc12c89b30dba28dc44e88fd166e04ac57f8b4284b30d9c5438b3b1286106a079c535167d030606080f31d2e2d0c5e78395167503ce5988b4281832ed446287d31dbe33841ec8daf013e293c6f888850e6a37f444f8e8d1b6e35dc059825906ce03045a18bcf176a23ec05983390bfa0c245db85eb04ca22ac1f88a750c3a297c5bc40c19676371432d80a50322098466481530d7e))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c31640a5832202945db8e30842b14842eb421187120d5a103c317062a049a0fec15b02ba1f8a0f3cba31599069e40c841a834706441308376831f051c37f41538dbe0d6a09cc0b3078104766bb811c81e7338407940e78f6238ba00ecce10eb603046b78d6480372cec13081910036007444b8b8d19990306670876680bf33841ec8daf013e293c0608df1110a1cd46fe889f00be3a346db8b43027233d47248b891676371432d8dcd162634d46ba8ebf0f8e3a0c74a885b060a039c2a58b4502a62d1c0cf8457074a20cc23684d91c8a0c5c18a8bb70ab208ac55481bd186a063c27041538fa622b426c8f7714ea206c36089c1146e152c460898b0fa62d1c0cf8edf155a054c75b8b350dba240c59940e79d1a33841ec8daf013e293c39a80c11be237f46db81391c9237146e68b3b0cb634d475f8885113e1f1c3e98cf517122c4c6ba8e831d2a216c18288ad1686017c5a3819f1e0e2d140d18b0b1d923b7c7a28ed3155a31047738c6d139e3d2c4ae8a811376039c7bb878e8347017c5a18b451e0e2d1c0cf8f570cfe14d459f8edf03463b24222858f061602dc05c8c7c83471f4c0608df11b5e33845278db7027239246e28dcd1676196c69a8e8d07b2027c39a8dfd1d7e33d45c48b131aea3a0c74a885b060a2ab4442889f0f8e22b463683d511c6017c7698ee7139e393c7b7879f1ed63d6c7a28f4a831f187c0f94139831e04e45a181a3018204e44c9854083471aec53a861d02be068a0c7cf77168604e435d8e8d19c20f646d7809f149e1cd40608df11bfa36dc6bb805f168e2d145be8d650eb61aac49c8ebf110a227c3e38b311d2e264c7648e150fda063c76f89931e0e2d1c0cf86bb0eea0e943e983191ac22fc44e08ead1e8a0e4c22181a708063a9c40d815f0a823bcc47b816c831f063c0608139132615020c7ca75103618740af8aef031e28fa0ecce0b0519069e1e7849307a504e67468ce107b236bc04f8a4f0e6a03046f88dfd1b6e35dc02f8b47168a2df46b2875b0d5624e475f8885113e1f1c5a187d3033e2cec15d82610fba0c144568f771dbe2ab40d383a508da15f47648f451da60e447738ec31bd61a844958381119e1e3c7b789351e96273c0e08138834f1f4c76f8aad115a3ddc56c81539dbe1f4c7648ed31dce3b0c1ea8f4502a5068e46088d515de07620c5cf6f05e9054e7ab89e282731afc2a8845081832d0c5988153018204a45a188f30c721aec3df805f168e2d141d2818b0d7629d440d815f0c3a2bbc09c8b211186063e292895283171aec5a381970bbe10a435d81970a6e2eec6538de9051a26644d185231dba2b7c576872715b9054e5a180c10d762daa0a6c6ab164504e635d87bf02be0b0c3fe40c1827218e43d08b4311e6053402f8b471676065c5a283a50a6e2c2c22b88330e12329c221846d0182262c4d983490cc606b46f48af511e22e7c1f88a6114b63bcc2608c5b07fe0b2419f81fd10f237fc1998afc8183053402f8b47168a2cec0cb8b0b0272115c2368317062a2d0c1d2853710661c246538b471676115c0cb8775074a06c40938bb707fe0f1c45583b7018228443718e15179504e60a6805f168e2cec0cb8b4508da0fbc09c414d8c722d1440d8a7500be2d1c59d8197168605342ab898b1182062c0a988f309b21f0c68d85c904ba2bcc4ce86c11bd21d040ee418b968e1114185889082a72cec0a6855703ce2d14664414d968a2d0c02f8b4702a61f4c76f8e8d1b5e33845278db707b2027c39a8c111b8a373459d865b0d5635dc0c58b451dbe2d0c33f8a751eae33841ec8daf013e293c39a88871b6e30441cf889f0fa6017c746814d168a2cec664418b9aca1d6c5918e7b1d7e221c1cf889f0f8e3c1c5a1867f1eae017c76487ed1eee3d1420141539d2e2d9a0a6cb670a921f0c29a8d1b0b923b2473c88a90c56356c74e8b9881e733d45c48b1280fb3a346fe8d5b0f4a3a7469a874705f9017e02f8b311685018e6f1877906f5017e02f8ae91c92018c46280f300be018c2318b6b1a3229dc03e40f3825202cc5a18ac111e623ec525828d10fe329a03ec5ed0c3a30cc063849c80bf2d1403e88c500c6017c59d8b43158215243e185c913823b1426c8a1314ea00244eb89531d9a0ed4079818e81032704346407d80c6017c3e1854909b201f459f872d118a284c4e085cf0ba214cc2938b431582068c14d891716061fbc255892514de129203ec05f00c61f0c2a484d9118a284c76289c10b9e17442998527010201f45b540818f4218e44ce808116122c0c59684ab1572025c5a1891715461a8c6804081983a2d0a03ec05f00c615243e185c913823b143e98e8d1b5e33845278db707b2027c39a8c111676196c6e28dcd171233d45898e7b1d7e221c1cf889f0f8e13647bb8d771eae29d40f3853515ca19447838e7900fa29d402f89c109b2206c44780630a0a15243e18a130b9e02045818bff029a21245bb414d95ca23143f783b515720852040cc1d168501f66b286ab0c920ef43d68ab70fba1fd47a383051daa26f202fc06300be1b9c372818b118a2a940408b4300c6054c479818b0c72017c5ff86e70dca231403e8e970ede02cc0a6408181022cfa0a9c18b1676069c22b8b45074a018c0a9805f0dce1b9446281a117fe01f41f7824d008e22ac1fc8d3d16fe0d8c0fd83c716e5) (q (ReplayFast.packedGroup 6 0x68459d83d30afa2d0c5bc895310ea169e13d8694883b1bfc20e449d883e1cac32944778c122b545a288010202244c137441d883a11da166cb8919c233d427782cd093a169a24fcf070cfe1f4c7a286a10c920e04431867513a6273c76f8ee6840f0e942368401040d122656a88c5194e2d1430487ab0a2a1bfc393842d0a9a127c2fd87f9085226944898c39040911de21482c6867b08ec0a5888883772d1c466898b16862b044eb85150baa1eac244848b0c1215544868b0716020a24735872d19aa06bc52d8477067a084c0dd85f083af179c0eb4489968e275c2ea85550911055e6c186a10b51007e00f81568d1306441bb8b448b7735946bb8b8919ea33841668d9b1cf20b5c57b8dae8aab262c2aa45a98cea1a242d441e19eae07822d5c0bd044d168e3ce8c7e80fb37f403e41e19d920784773892d18da1e442d18e4f11da19241c088630d1a3d1456945a39d9207847738a70828b2d141c383ef028a275227bcb4304e60f1c14644f38512130442243f59316305c4af850b07ea24244f48282899b1e8425c8117108a18fa21ec84913ae280221bcb43198e21d421b895f02d9068e5a281a304c206c46594329968618243d5854b168a262c56a8e2f0d7210f44c1895306522124080816d0dfe2bd45308a5b0c9e184c60c87150ea22502194c54b1316260c5a187ab1c5e254c56a8515168a0e1c46087170d46184c5bb8c190de20ca431e8715109632aa194c6131316152c27987ab0d722d0c1ed887514ee04444af8329137216ac27043ad96862d140aa8bbf075a27ca24ccaad0b8d08161c38b7710122e7203ec7ed040a01f217bc54b070e2d143d580d501b612e435382f70b9a13343cb85a314ba0b2c4ca8985067e12645ee8a5b148616ec38183b309ee255c4ac882f14a515f625c878e86832d1400487a283171afc0c5400b8016060e0c183408a6314c42be47939e8a171a1fec387168a0f9c1fe478f8b9a16923c6c9c312d639723c4caad0fa51de625c829a8ee3142c2a28c3c804f033c013476f8a5a32222cdc59b16291db603c828881f303e4447811515551d9e56a88068237134408683711c0e270c687888f0592046c20e460d95aa36c422441b3904e1832055c1b30156089a3a4c9b3146d15562aa84f28e77173417b82ca8e730e1c1b38c5a8e5b2d0c4c58d390e391c9e57286df0952172c28a86df0852127c216462195ca231436f8ada885b1eac22f8723174e0a2210ac5cb04290b360d48620852f26cc59d88c1052e0b3421484590859078674681e08e37262c1b886f68e2f0fd46e047158e962f2419a469b95aa2d0a13bc4d905f21d2c5798a2f089231ac34d899913461aa413b4713943200aa385cb4310422e5477988388e0b212c141455184ca1542377c2650f86287236fc7ab1c5d13c62e684f08d8b115c76b858f0aa631a235fcf071cee393a2e2c0f90b890a0e57a82830519171e63683d511c6198c2e3838089873b7c26146b789be018a34cc0df01c20bb470381d88b8f360c33a88ce890b39e42e3445b8f0e121216bc4ef061a3a0c16b42f789720bda0a3c0db01c6051a206c40d04c6116a0c1c3d90306293a346cf711e091a267b788648ceb3dbc782466d9d062da2331cf77125519267bb88608987130c458462b8986229228dc7890f9911f670687cc878306441e0418f8b9a063a163cba5058d075e33a81d6877710041dd43c38f420f0a157c2af168d0efe23e8b448023004428d40dd8daa0efa00bc01701b9189e1cf889e86270c4c3134623968a05522fec8c11ac117ee56a86b68bdb262c4608557021a37a20accad5131614543d586090baa1b14385873902b212e45ce83cf14a5177e3d08b9d11e237a2178c3a505e1175656a88cb1b211746268888e8b5b102c2bec2711cb1159628a890907d61a620e1c1c3066d006e54d86d50da633543fc89e48033006400d421186c608422a9c0b70bf915464c48b9c8a4b225424d8a3a8a3f2d1c36488b685d7134c17542c7858e242a201c45f08050bde26682f6889b0a1c226450391c2235c19c44f3896627e2029c053149d13c625c84f089db0c1414644b5897217d2256caef078d12ae59f886d0e91129653b8694840b081469a449d9c9237120f5c1eb0519124e5a389d718e112163e18785117111d66708cf517121e3204bcb4715ca275c56088c5012d11361848c6e85ef173417b866c834f11d40d3443d8a2a384221cc7ab0c121052219cb4715861dc2099c13318b9107e05c80b70969053e133814f044d106e59d85230e761752201c68105110fde21e844d109d039659d86c915ce03944e641098a9a0422077ca75103636c4309884901de0c0a121cb5107da090a1b4c43d089e10d2121c369048611021f1c43d0f310f4e2a68549152d0f3e28484ec828308ec0a08628878f291c6d243c38d46181431c866a878308ec0d887ea877b26dc50143bb94ee36c21d6c84902d90e9e578880e870f2d0c598435b8f621e844444349862a0c5c0a78a1e865f31745af432b8a921e84717432584be1542190c9c111ba272217ec54905f90c162e6832085fb1f0428f42f590e6154a0a9c15316750ade6d78d6506f236dc19282b68587206c53e42b79b5e1aac49c42af918a10e214dc5cd0d4e2f1a12ec81917d5096e0cf86ee834f069c14442498c7218f42f542318166) (ReplayFast.packedGroup 6 0xc2249c48b0e923b3c41f858c881b2d141f383f910410fde2068b45015206ac1858a8f13e20fdc4028b4888470a4421189170c3e1fc4505860089130e9416c8d0d053911f657a87e100620994392447396aa28ca1d0c3a116b511266ad8ae3020d10e63eb856082af12e452e41079dbe041c3c484c302ad10c64eb8a1b0e85045608a8668883329dc5f4437d97ba19f419f828906de35ec5a542778a1a0a2206cc8cd0862036478a89df04ed0b6e4c587371bd103663048a63130e200c02b85be80df06c45a2837d048200fc66e8d5100de00fc4db828f1116136c16d870708721062037c6bd00de036415644398a4e09f2044c6390f862b342c1895315ea19f404483b287e70a3457a8c3e870b1aec59d40d98ba603620e7c9b31c11026e56a81591aca0b845e08b3b0d5635dc1078d351d3e37646ed874719ea1d5c04d82610a2a329c3d58439051a1df45ce41bb9b8a2cec0dd81ce819713644d987490bb6032c1448b410a4e16f21a1c4bd0d4e29fc02b4341949e35dc3bf86ab163902863eb847304fa295c1498583075e0282194c583107a20ea172cb47088a067c46842bf9eae19fc2e3427794c6245c52984b7021d06a61a181a880af12f402b420795aa261c4018a4c840b2c6c35f41fd8c56041c24c41e194ea1c5455e41cf971e35dc6b286ab1d3e2c720ddc34519e9055e6368c4102ad068e3e98e0e83072d140aa8b470812214449f41599b920fcc5a24133968e2b0c2494123968e2ba428f401d803a04cc0dd40ab82461eac460898b0a2a2b54653868f0c1206b4665844915ea184c31a874d015629dc5398a6d0ada298419888a1022102ae4c588c115aa06b40918ca715ea145422486091996184c31a86f102b22cec595868f0baa1eac0558b450a2a0fc44f48a8f0c1902ae19880ab14a6246c45941598aaa23040ac4123833e2d14460898b0a2a0e1c0a5876316fa048c3248557021902ae130819f168a23044c586390c7a09242a5888901562d0c05789f903962b546f48a470d7a193c0d686131a462de441941619182262c28a8b430baa2b54653868f1bd2182452381ad15ea247430986350de222cc4af828914a617e2099c3290039048e28a838716ee2dac42485f0803b2d0c0058b4718e6068437c86f50d922cec00e80b30346321c31e8737118a2b9453a82f8803b27f473c8ce1149e002c5a38c730d920f644628ae50bca355c1938d770306180c6fe8b1b012e2cec00e8dc50de2376c0d08ac7194e275c1c38f070fa63b2467a8b89052a1ac410784dd10ba048c3ea8133168a0e1c68c8377057e0eec132854d1bb904ce6b283430b76383c63683d5093d048e4fe8e7919c2293c0058b4718e61b241ec88c515ca17946ab83271aee060c3018dfd16361f4c7648097167600745638ca70de20a54358820f09ba21745c48cf51b8a1bd437c81a11e0e206c53a89c109b2223c09189c110362b945a2838716ee346434482bf04f609942a6899a8247359457a83430246270453a881b09b2223c32f87370c7a3b7c1db81e082470a344a98613183101d63098a470d463062005cb4300ea002c5a28dc915aa14546d981fd0e3623242a485830aca1f9c1f585fb0b5e16b2005ca65070e01d476f87d31d9227f473c8ce11aee002c6e483c11aca1d6c52781830d5611f429d8539163608dc6e28b1d0f5609840598249173a3d1433f8f071d1a206c53a89c11ab61c5421480c102663d5c2e38aad1d3a01f44548b051be10306462812280eb2d0c7248ce11aee060c3018dc51b922e240608cf50fa63b240058a4f13fa39e429d807502c2359435583850a72226c26e885d039e3b7c556407599c235dc0c18603001627f473c853b1b8a37245c480c119ea1f4c7648a4f00ea3594355868d070a14e426e885d00ea182456a867f1e0e1f4c7a2820513822d14004848b0e460d02102c1331eae171c76f8aac839f073c7ab867f1e0e3d142e381cf0f562d144eb845f091612240888db1148e1a8c1f888930cfa12820e7c7ab15aa37240cf8b45074a1004547820702be1c3429b8205172a1d0c572833108521c4a0b0cad5033e2d141c38515108e2ddc68c86ef1a6e21241d883bb0a923b14214816105ca0bb458b828d08a22cf43b3413394ea2b546e4819f168a14541d284570a6e0814604846d04ee072c0e783150c7218f4099822880eb13644e08a751b92067c5a28387029608ec4238b7716d61bbc45e822b109236c46cf84fb0b0601d449188108e2f1c8c76243c183222d140a583c106790dde11d814b12920dda229c61908a507f60fe8e1a8e17224c31d81a68e0720640d946d59686085426584b912ed1b1e5a386d511be1fba35fc23709ba12622e2cbb112a6276436345098b9a142429385c48b63291c2d841eb9686254c3d58b451586275c3858bdd077607aa102c7ab168a0e1c25c82050d4e2972346cb1b0d5614e21a0cb450012117c5a189d710361eac10a8a7509b20d04529888f15461cf457a46498f621e7444442c7802202cc5db82c68be318345a142c7968e250c643875c80372d1c15588c5158e1c3c00d84928237206c0868e2501f101d640d8ad513fa0e1c5a283ef0a2a046c4d28e131c0e28a44e18037058e01d4164411b90362b544fe85150bf637a4138811a8b532d1c4628ae5168a055428a881b098e250c3ae8ee30f56))) (q (q (ReplayFast.packedGroup 6 0x2b945a2801d02aa10240518b4715ca250c77140a3967606440c183d30d2a1bd437886f90afa0a5461040a18b0609f204dc2791b323a72042c39111c63b0c0424089968a0ec436840859b06198c33a88cf070102067198d1080fb10a42c98ba480f71a140d98a0680df0bec054836f1b0e0d5c18c89c31a3d01a64e189b3151101865a381ab08d1011620c8820806300c40ac8a6480632d14042806f167e00c45a1858300f60224022884914520a3c28e4045968a02a4040806f167e2cec018808500d2052c1f48b4300fa05640d58d25077201842898d3f1a060904119826304a6099466388750ce60fb46a28b4315aa1b3c2a489810eee2b9402289710f0a116c5eb836081132d14054808100de2cfc59d8031010a01a40a583e9168601f40ac81ab1a4a0ee403085131a7e340c120823304c6094c1aa835306e6270c5a8844f0112028c21f843481132d0c56a8cc710623b6c4c0877715ca25c422d406180f62d0c56a8b3f0b061f5c2b188c1130e081c050852f135e01842588a77122a18ca03ec1ab048202a40a5823304c6094c1858e87169217641c4807d048501be018815900d202140408b430b062d1459d81ab048202a40a5823304ca34941b78d5116ee00fc1f7884900de0ee45a18ad50c720af45ee8acd05921ad416a85fc80df2d0c0378e86810302245a28085167601a46928080811314d459f406980d20af459f4069967602145a28069006206ac1b780a902b20224390809a81132d0c3cd863901be022204dc07b0c721f0c5668b4315aa1824214809b06320c5c18a8adb09022edc290828d020209cc510843681370d544608e3d15b60a3457881011061022607188f10e2a0224424884a8103056453a80310c722cec04281ab01021f0c4e087151bf22b346c38319168634043048ad5103610a45788a2108221a0c23e8480810318e42a18563108220fc4bd89ca80d30564018808501362d1403480310f3618e404280a906de2314572808112862d0c5ef860918722a246638875138636c463d409b967e046404d8ac7118a2b9471d86390f8607ba04dc0a918c23a1a040c15d02b6026a034c15914ea032c34d80310a9218e45a1806913ae09cc3e1808081972cec04283951689026e0548c6108b901a60188069010a2cec5a280cb010a2d145a18b3b04c200c4054809b1851032e6c38317062a0b6204dc36f1676098431c8457074a06ac054815d02b6086c3d98c1708460064096848903a101a659f8069168502160188b47118a1a5c5a140698f3618e440188c5158e38ec0fa893710f100c60188b4700d2228a03ec369168d01a60348b45167602a45e28af7168501a60188b47168a05740ad845102b218f459d80a9178a2cfc6c38b4300fa2cec5a280a900d200c45a3815d02b6114459f81ab06de0d7c1c4829913e2036410486bd0fb62d1c2bd81ed090d01f653a84d90e96230456a86090f560b6a034c031168e01a4451406d94ea032a034c031168e2d140ae815b015205c415e8df116762d140548bc51aca0b840ac8d770d56213450b81150fa63b2476f8031168e05740ad8451138206ec59f8e7906de01f41af8aad168604544608df116762d140548bc51aca0b840ac8d770d5621341938a171bfa227c3e98ec9046e05740188b470356056c234881b1eae114453a863d1d1a06ec33f86090136021457181e1167605645a381ab14ea02a44f88d9b00da2ff41c98297048a0c0438c844f00d2325a0f0cee71d860f5447186630702233c33a8f451b0505c622e82bd167d01b66cd87ad1d4613640364115968a2cec0548bc500622d1c0d5863d02ba056c2288a75168618245418469103602140778b4913862304214848108b214b41568c96810b1a9c268865d0d82300408a4031967602a4018823d045500c631e8031118a2b94245815903c100c60188b4502ba084c054815b02b22cec59f8ae5118a2a244e18ad706de269c22e8d3f0c7a136453a87e50c860be449b86a70cba05c45a1852d167e0dbc59d80a9178a056463981a113e211f41168c0103f202141228b9f008222fa109c535167602a431e8031167e361c54488e1138629d4321893b126e2bd432e876080db2cec38f82650ec100c60188345167500c65a28b3b01522f140368031168501b659f806d047a08aa036c63d168610e4531837f06860112018cae516762b0c4eb878b19422cec249803113ae2b9446b8b4501522f1431e8d6900da10e4531837f0686300a036c9d711ae2b9459d8493006202a45a2836f1ad2056c0ae863d15861e2c5e28609136e122c56b8af5073a11441af821f07e2084c35e829100da02a40ac84d3076609946008b9f095e03a44a9837c80db0a24241852d00da209210fc3a116f21da406184728427056457a836f0152208453a82d50fc20b24132804118022e7a104cb4510420f8c1fd823908822d4206cc3d707c61b8a018cac3168a02a45e28159041218f410980d9168a18244eb8ac3136e2b9446b8159091618f42088ad715ea0e7454784310e86283c018420995ca275c561878b136e235c054857f11562aa4387874312fe2c045838a19043e08221cec5e50d8e25ec03c8a33102e254c1f8837c842702a45a2815d0c7a10041df8ae513ae1e2c4db88d707ee0f84226870f176e25fc58087db0a5a120449385d7145628c41098163073a) (ReplayFast.packedGroup 6 0x845a28849074a2d0c0508dc90c2e18e40cb82a712a61b3475b80aa80873184500403d80422d141c3807b007a211c69b403d8a922d0c01e802100f60e1c07d810712762d14044879d0a1e0fbc4fe8ad50b06046402a838f075e0c546098047067e010c16982808233038406780df0b961074446840a820f0e1c2a48e971cba270c10a40fb807a2f843ce850f01f504063e183bc81f725944b789750b42058c09d84808163099447a8b3a807b00f403d8387059e007202ac387168a324c02a8d3d016102862a48bb8807b01ec1c38021007a163c423402f8f863b14328802f051a08dc4098c4111c6198c1c088cf0cea360c6368aad09ba39e453a8b5d1d1d00f603d8021168a00f45be8b430f3a00f403d80210202041c32280fb13220282083c07b00422f843ce80fb13220c1c0504101807a01ec1c380210112041c08c88490202011a08cc07b0042340c53a8db0820f008403d8387007a022408388490202011a083c28d070e1e7401e81070ffe21642488514820f01ec07d8020814312ec1e780a082030e1c05182e3117503ee1c38b4501120c2c1b380a3075e0c7c023403d80f60e1c0108b4501f601ec1c380210a961f0c7628b451b922c345a189b71a060fbc0cb81b10f022ddc3b1832910922f646d8803d0c3e0a341a5800515e2179c4a681f3162e136c38340fb9d962dda06ec83d014101ee03d80cb0039036631c87ab168a0e1c1f88b59066238645a184b3051a160c56a840b194d032e3d58021168a1024395862316860f7c34a83db0c121da420f849d1092067c1138b3b1a4209945778c770a56254c5b084b90dbe059c391407b80f61eac0108387168a3a5c2c78e5d144e0c2c2a689c3016e02e40cf84451d6e1af463e8dc9042a2a3454e8a9f072a35a457a80cb1012055c0f540cb8e6e0ba43348b8311321ce205dc0db096902ae1a58beb0d46206425040a3861613aa03dcb430156152c4db8215019602ac2a589b7042a2d0c304807b0f562d1405183f1099612cc25c89530e86207c37e8701165201d414687f314a6114c14440a3804201ec5a180a30156152c4db8215168a067c6e48b0b015e2bdc3d583df077602ec06d84b9173a1cec28485f50c6e18ec19f89610db1032e00e8ad50dbe0eb205dc19f1d6e0d2a057c4450c12067c3d58b450c7a05740ad8737062225344a98c7d15e22fac148834b1032184c351807515461bc455840ab968600843d580af015614544c5854b021902be0108139070d028e580802115422a7c5468b4300f62d1405d80cb004201ec5a18a8d153e2a8458080bb151e2b9430487ab01b201ec5a1860915ca00845a28a8f0146035406f85b1077607ac59d83df075e0c4c5db40a380422a3c2458b4315ee2a84572860900f61eac06e8b01160e2c3454f8ae5168a0c4c057863d01461cdc08040a3870e2d14547815d02b62edc35e8311050e253c15080a31041037659d841b0c3a308c627870b1c4d036622f854b136e085406c89b70a96117c30487ab168a036c17b86d502aa2efa06cc95306962fac3098db10d4620644498aa319a1032e00e862316dd02ee2458ae50c121eac5a283f10e86132c5208a43096612e44a987450e9e059409e846701ba0c6a057c3dd09d202bc35e40a385a62fac07d82ca80f700840cf8849153a27cc4ff801c80432d1c5a18ac313ae0abc06c80cb022a2d0c5a389d7070e00841678b4516d6346411d814b1b9208ac05d8d3104ca3b141dd80a315861824245807b061e23742738c9f08060bb40758659170101ee5a38b4313ae2b946b484d91bad008606c80cb022a2e246b28ce106f233d46f88d5f168618241c38b450146154c7838b4715ca275c56186c70cfe3d146e486ab09162bdc73c80210c7a18ec5f78a5309ce206428f87ef1b8a083c3788075020e0fc40ab89c100f5041e67083d906f2299c28d8dfd037e221c1cf8b1b070e2d143ea811907be3d5c20481071aee06a2010cb4709162d0c30487ab0196028c57289d715861b1c5a2817107e21d0c6f688eb0d220ba45ba86ff0a1e148435284e7051232c401089c304ea182c0ac862c82e32d0c30487ab0e6e2d1c24580cb070e028c2a989d715ca04640b8854d0e46140c316881913862fac4138a47101505c606c80cb022a028c1c3855302322d0c30487ab0e6e2d1c4eb8ae502e21bc46998075051a270410a417196862d1c4eb875c82b309445344119870e2d142268bb7115504565a28231163e0072065cb4716862b0c4eb8ae5168a235c0998b0716021b4c37d86f50df2032c5a18433167603640998b4715ca275c56186c703422d1419e82610df21bc437a86fb16022c1c46b8b4313ae2b9403a81150c7a294c3be81b70ace000440c8c4303262fac07d85a50b4212e44ad8684822b2d0c03a86d316022c1c46b89d715ca1cdc08a8737168601d446b8ac313ae2b9407d882d101a0a9452d811902c6178c2f0834682330a3459c87f319ee128208ac1010b4a1684259896112b61b643818cd48197032c2a589b702aa10241ef86950afa1d0c6f6807b01f6206421641019cd625e44b6881903662f6a013c0df004d036604b8b4281972d1c46b8ae5168604cc4eb86fb0dea1bc437c85c1160e2c045a1807516862b0c4eb854b136e085422f8ae505ee30845c189531132296c3dc82a51659028e28a8b47118a)) (q (ReplayFast.packedGroup 6 0x257c12e8c3a80432d141c38d3d1b4d00464e085330a4e136464580a1000a2d0c582895309fa017c0088387168a0fbc53a8089005e0c6469e845107be0a3c6b6803705ba14746d88a1505922694010402f938214cc29384fd160a1524050800500be00447648a751eae3d1401388490c8e0b4468d8af11dbe2b6c01788c11e0d009e0508b43160a254c26c85490d762cec53a881b13b226d4013401196861aec59d8197168a0e1c4ff8011075e0ec405180a080ab2d0c53a8db10852206c4c58c1703b21a3c5228e51100220ac285861910de358a023cb43085239cc6f4401196861aec59d8197168a0e1c0088eb713fe03bc42483af07620d2c0518101020d007e59d826d032e2d0c5a2804312a60a3400f89d9194e0ec472340439676065c5a18953051a39bc0054039968605b44a989d9136900865a18e4b1bd20a343a088a703b9005e5a18ac1118a005c653872b10362b942638b450012275c0cb87a106562de45c28953051a22640bf860f076a09bc4498145084a097c55187250a61005e462881b15ca131c2828b4313ae2b0457285490f420cac5bc8273002e2e144a9889914b62984146833f11fa24140c08c790f7100765a182ab19c9006e4e0854916862bbc2318305169e0bf426a895f078e373c43b8e4a802f2d0c1958c2e80230e1c2a685570b1d00165a28005003a005c0088549163d004600280170a9a2d142a48547138200740aa85a90bd6194c1328b3b16322bbc2958c7716c2186c30a89ea800b00140108b47002e15345a283870036206c2a489c10a06154c19c853f06120c742d985b5176e2cec2f5825f168629d44558ac308621382002cf57000a2d0c0108b47002e153400d8b45070e275c0088021168e005c2a6801b070e32bc34b400580422d1c57280170a9a2d141c3801b1e0e001440d8e8d19c20f6467a8b890a9227040298df114ce140c443853f104e0c742da85b3167637144a281910cb62a5c1a08dfd1a6a189c29a81e51cf222a45a18f450cfe1122010c0170a9a006c2c78386802f206c5a28021002e006c5a283870aa6011c16380470071005e00e8b1f008600e400b89c116da2cea01cc00513822d1c56380390a2a206c5a1815f18e61bd437c86f114ea136407c841100ea24ba023c03900360e1c40d86c5167627045b640398072011c00d8387168a154c5a18ad51036067c222858f06163adc05c89c1087a31f406088fd02fa1882023cb4318e61bd45a389d7118a2b9428a8005103627042638a751b6203e41a54039803a00e40218b450042270440d801716da2cea021c021168a007458f89c116862b5440d8ae5118a329c263804315ca206c0108b45118a131c5a189d70072055456a83250ca602dc36f816d0d7a21d2021cb3b01ca13b200bc19f02aa37d41928653038e072c05b801708a231f201ccb4716862b9440d88c5098e275c5a281550dbe205c4a985a710e900460088503014a048c59d40218042025c5a140218072008400e403d9e0e21747018f070cc60e0446786751b0631b476f8aac80732d141c3803907ca18e41d2879d04de2d0c1f88ad502be182408b8b75101a05b43b48a1b1aa615c4056828880732d0c00286bb167629d40108ad509b214545a2801b0f3a0e1c40d80390946363419180891b620ebc0bc8175004e050c3f484510d7a251c08d89291c26020c0e989c30fce171409d83c88073008423b8b050071009e53a8db1004e02845e589c112a6329c49084f8807323cc53a80d9051a2d4c13740279382009a010c3870036163c0d8401b8a96006c0108b428037006c5a14021968a008400e84a7004200e400e85151182262c347893b000a29d43a48b4510361aec59d8df50f6204344a9842902c23aaa01cc0210a2a2b542ea800514ea1d2440d879d0bda354c2c1860710a6184c3128a47030a10542d68d23032e14b431c8039038500862a5800514ea00845a388d715ca1d244d9881b168604cc66a86f1107e01d439f4021800a1eac53a87491366206c5a18021167614544c586b912a2166c01e848b04ed00f6460819f13662d1458580ef085234bc24088010ca900860028a750e9226cc40d8aef184616c44af85f7118220fc39f400b9a8627640fb4005968a0e1c01080050016211c69b400b8042067c5a28387007a1534005854b0079002e2c7800b07a6372201ec021007a010c002803d022a1b7c6e48021033e2d141c38445144e163c72e855306163adc36280b913861af463e821503d5010e065800a807b14543d5898b11820434021803d1685010e00e8b4315aa06b41d6403d8f5614544c5810d118200840cf8b45136e27741858eb7007a10f41728adb102e02bc1dd8694807b254c010803d15ca275c56181370e861bc4547807506950016002872b003900160108005070e19da002c043000a143c49d898b11821a3c5a14043800a155c080802102720e1a002c043070e0b3c00e8387168a010c1f785570f3a00f40108d03008e18e401085570f3a00f40d58043070e340c5a281b1029608ec5bb83c10ec60ddc3458b43109202846d882650d9a1be437e8953051a0d2c5ec80dd105a0014578861f172207a42f388c103e618c2023cb3b0fbe3a2c30e8aef0f2a1b0c3df85a30e6233a444988190e21010e5a2804300760072021c021008604e41c3404380420c2c021879d007a) (ReplayFast.packedGroup 6 0x17c6d9897b12fa01d4075857f01ca23cc070835b0a9e12e470d85eb0c7604342cf8b3b04ca142c577861d12be294c72b881914e626a45f540eb8066001402f8db300ea02cc5a1886f1106220472581e50e96099412440e5800a017c0268b450afe2d0c664838481c30d6c5ce40dd9686254c5a2819f0afe0f7c1dd8de9015e2a2c1a540d996862d14002805f070e0bc466486bb1675032e43a8b5710920eea026c033168a00140ad815d02aa114402f804d1b6601d45a2815b02ba1144002815500be01346d989730066052c31e8b43019602cc0cf8b4301b62e744c482650569032e06589d71582329c14183f1151e0152065cb45000a067c0ad815d08a2055402f804d1b6625cc019871b0c7a2d0c4a980af110622043a54075819e01d2057cde903b21c247568813074e10d2030c1e7014901365a28b43000a00cc31e815b02ba11440aa805f009a01847098ac1118a06b4051409b9d8a2e8c0524061809a00146d78b45029605543558ce1149e35946bb875b09be0f6404f873500c6221c1cf8cf5171213bc44d838700be1f540ad815d08a218f401987d31d922d0c33f8f4500c22d0c5a2863d02aa001402f815b02ba11440268e1312fa260c05140619e0e3b7c11b8c41015e15246f8830d0cda026c5568c6d0d42299459d8dc50cb6018416b8f571b36062a057c0051c26017c5a18983014721bc44188810e961de4725404d806600145a281551d92017c0128f07009a028c25c886f0535013601987d3000a36bc5a2814b02aa1aac6708a4f1aca35dc3ad84df07b2027c39a8063110e0e7c67a8b8909de226c764805f085e0c34336809b10ba057405b86bd004a3c1c0ad854d08a218f40cf8b4306ba270c76f8215155a31b41ea804d0a5618745b687cb0bae1a7c40987050fc101365a18ead0c7a2cec02684b910de0a6a026c04d13ae2f9a051cb45029615341b889830fa600146d781550d5633845278d651aee1d6c26f83d9013e1cd40318887073e33d45c484ef1136017c217830d0cda026c42e8b43033e056c0ae8451016e1af475683870faa18f433f80a3168a055453240a39676371432d804d05ae275c0af8d9b1eae068c3c9404d96862d1402680e307763bcc141404d84e60a32019cb45000a067c5a1838706163adc1b38445087a028c0ad815d02aa017c09c80af004a153405b8c5d043208741ae86bd089a253c14382850066270c40e821517d635f452389530dfe000c5d985d705161f2c296804d11d102be1c38b45000a028c0aa805f0272052c0ae863d02b62d0c185843d088a0d9c0cf8eb70b1e0d7c1ac896312fa25cc10a80ad015e14b42958071167609fc1ca894f050a35a440e82df15ea2fac7798a470d0a0ba400184b9092a075a057c215091e175c2e686ff05060eec1f88820815b08545a18b45074a1af46b480710a5a18c42eb85cf0b9a1bfc1418db114b62984539856c81470e1c5a280a3075e0ec462e858f12c60c2c4b980ad000a017c4b58b43087a067c75b881b070e2d142c783a5033e2d0c066889d104e1a4c59d852d1b02352412f80710f621af4052804b12a608940b588e90c1e33ca056c387168a028c1d783b118ba163c4b9896b12fa0e945a1830b087a067c75b8139042a2aa47628d6912a60a344078db1077607243b186950506294c3438ce681470e1c3c68387014604e40cf8c2d16860c2c21e83671d6e02b41c380a30272067c4ff897d004a02bc6a383bd17660362056c58f06ba27cc5a28875138615340d88005033e0e1c02f8215198e0e240658ec504ca1f2c734822f16761ec411a8e190d662022051c00500be0c2c1c389c1033e27fc5a1843d01ba35f452380e1168a0e1c4e0819f13fe02cc0518e971a8e02b2070c0e1033e30b4290886881c3254c26780e112fa00940568d47164903862c781b10a9a165c11787b11c5d0366002819f13fe2d0c185843d12a603840cf8b43061610f475b80d881c3017c06ecbab09ea0ed206cccc701972d0c05d857f1b6102ee5a1857f069502be5a1897b1a0902b65a1897b1a0902ae05e8e2c814b035405d40a39686028c052897b1a09029605180b3033e2b945a18387118a34145bb82a314ee13940528a1f094e15243c2881b022e0962052c0a316860e1c74b82a314ee0f741f389d716ee21d408888c51582329c059819f15ca001402f84170dee36cc38d8a6b080a0b042138d0d062e1084356856b00522bd4479827f0336067407589f719462e2c5fa8a491db1028e05988751686275c5728005070e2a9c54887731862028c5508b4312c604844be89630ee62a44553819f15ca2d0c0028387014a287c37286e71b01029602f8139194e06b457a80eb16862b044eb8cc710ea11fc4d480a51a422f744bb87f902d20432051ce97194e028c3b98c31154e067c5728b43143e31d42a4811710362eac25382588147017c66386f71b661c6c68683170d5a029457a82c101d604445bc802907e623cc13f819d02ee028c59d86e1034d02966638809131e1a741f940a388020ea2027c15b001e004c785404d809e01345b840899b5e321404f8b8f0e6a35dc6b286ab1d3e1ada041c4b9168603c45cf811f08f101ee5a1895317d620644d787a1015500861c38089004101d6460898b168600de06f80e103b100be59d8aef1d1627bc2a480a1168626dc08082eb12a6)))) (q (q (q (ReplayFast.packedGroup 6 0x381c0ec401d967e10a45428edd1386301c291837509550026228839716762d0c35d8b45016630a4133839716760994451831706320c540cf857f074a049c2ac83f9003a0024127844306e62cfc5cd88370c7233e4587802e801302cc024828f072e2cec614826b04ae099c13288a30632067c1058b51087e0bfc5cd8ac10db623ec01e852917ee245c5fd8785158a0024283835713862fa4525403d806210fc0cf823d1dba1cbc28c821718920634039805905cd00be7158356803b0d94376897b12fa2ef44e34009926e10a448c891b03e21742003cb45009a0014003805f00120c5c01786bd198e21d46d78ce107b2027c5278735070e1f546bb801d1eae3b7c3e98887033e2d0c33f881b0d76220c59d8dc50cb629446f1839f007a184c55f822116ee3d146b2811d14222aec3ad8e7b1be2386c132889b057633d4113866d17120b5c0e081fc807b001c002805f10de21f440d800906321de45a186831c9500be05c8005000e017c0048319009a067c5a18aa91036270426c886f0d0607940518e4b17de13c2003c01d00120c640268b45005e28a405c804b000d00be00e8009009a067c5a1802f15ca275c213881b048e2eac19d8cad1ca62cea003c4e5168a21240cf8b431036270412386831676097c1e986531c5e254c50a803d00860f144e881110d96296c530856d0f6e001a01eca7710d61a5405f4033932e37ea017c0051b5e33841ec809f171200bc67a80530e6a00740048317062a01340198ec9168a067c40d82471676371412f8a51007a001432d8de3033e35145a28edf0fa633841ec8daf013e221c5a1867f028200ec3148d651d1a189c11f823508ea08dc73d87ed155a3d5c1518f45080e0afc04283011e0e3b9c41b8484807b2dec1978955025e07140dc89e103f214b4656402f968a0ff40268875003a002418b8319062a00cc0cf8b43070e02cc0a7826706b60cac01d87a70546206c4e08247175608fc11a84070d062cec5bc802d1a8a276c5a88e1512c623646c089e1108a071426080510de500b640d8b430222088c00f40259d3a00f200ec0090c820134002857f00bd00260268b45004a002400e83a507fe0f6a00ec0250012024c048808f011a01fc0268b45033e2d0c01680bd145a05441ed869510920ebc62e81111c26089c1958c911c96206c00d886b003900b65a28b43000a017c14c838d080a2cec1ed869515de14ac30e8849075e0ec46278c5d02221bfc0928352804b01340028387004a2d141c383e7009a0fec1ef40258aba017a004c04d168a00141c3802d0012017c012802f00ca08d46318ca304a901960cf823304a6328c12a8064805f020459d8aef00fe00244f78025000a017c016804d168a067c1c38849074a00bc651805b0a92028474586d70eca077c053876300f500be1aa835f005e0e2463182288103002459d861d15de0094002805f005a01345a2819f070e331c64e8081009a001402f8cc716762bbc4f7819f070e328c2bf81df00b502061aa835f03fe0e2478b8c6300b60192012c009000a017c016804d033e0e1c0d88025007208bc040836d06c61dac4c98b3a810301345a281b1000a067c1c3802d0012017c0128039045e0d741c4806504a6264c59d406596a21b8c68a4039846a318c013cca309190026016804d00662d140cf8b43070e002401c8033168a0ebc1d88c5d074a212403f804d048e2cec0138652807321d416883cd012a2bc440d89c1175600e40d8824707922cec296825f16f611b40de80808073206c5a183871c2600e43d8823519460d5412388d900ea029400e4039932e288c59d401d80722cea004c04d168a00241d283af076231740728247167500265a18ac1005a01345a2819f070e02540048099036200741a9835500ca0db40554099870e067c026802d103623147108ca30132067c02688c515ca206c26388750a9a02d45a18ac113ae2d145bd80e702d902d65118b3a8133194c1aa8a551675025601d8ba91c421b8c651838906ba00941af402d805a091c59d402d800a10fc03f804d00662d140cf8b43089e080407e89310876213c4eb88c5075e0ec462e8e13035a039402f802d0452076c05084951996348406e402d833e2aa446281ad1686329c5a287b10476032c572843f016a026404a8b431d8a2e742a28a53005a1fe449e846517c5032e0ec80cb12ed039600b865280ff01345a2819f16860e1c0728a1f04ce1e9c40d89c10aba03ac4c68b3b020e040403f8ced01f903ae02680e5168a0e1c2ae84a7006602cc709819f143e104c133898901d61e9c11a823f10362d0c08a83f109c62f9443a869513aa212420380f101f603e4076840b09660fac0a488ef1ab1045602680330166384c072819f143e104c0758b43022a231456081ad16f1045602680e5168a00cc0598e13033e287c2098267131203ac01d8b43022a25cc6c08291108a142c260868f00a210a435e8c9702222eac57888d8822b01340728b45070e157425380b3033e287c209826701d6270440d87a716860d4c70a839318c610fc1e684351092113c1e481111676148c111886b1c95041e1c984550699040611a80b3079503f60cf843f089e10d207dc70913da10d457880fc81f3384c6658bdd01fa0cfc5788a7b1b1d03c64628ac119960ed2075c8f31685039601980b31c260134002819f1686) (ReplayFast.packedGroup 6 0x92014c3c50b6e0ff46a28c62804700045a28009062a0c5c5db819f000a007402f82670f4e206c5a18a2914ea28d46888b3b13c207143794021851e13cc028401d80022d140048315062e2edc059801909ca003c18c830b000e2d0c0cf871b0042089c1248037005200f4059819f00122d1418a8317176e003c00c8021044e092438d84e506320c2c5a1801d1816008c53a83c4807b0e94535402980f21864309827108521a3c2858289182a19bc551402393c221d438485de80432d140048315062e2edc5a18261167615fc35d401d968600744248875198e36b4141401d9686254c5a2834b198a2d5c65540198012000400284130042017a007c001168a002418a8317176e001c5a18079033e001405984e5001e017c38d801900020014007805f00122d0c01088f280332df42f58e3101c2099459d8a530a1614a4086813509fd003e0048b43033e104c4798348801300040038b4300f2067c5a280050166384c00c8db306a6017c4e181550826287c1338989001213343c18082801300640598353138600247098b43003a003c59d8023118a275c08880468047003c59d80b300022d1400c8db3070e0d4c002805f02aa067c13387a7072603f42ae8100801f00740008005168a00646d9805f082602cc0cf82671312055450f881b06a6270c7098007168601e44c68aef08c632e431f82890a5a0a3c1f584b30a2e16e462284290d7a0304007401d80022d1400280191b66017c0aa819f04ce1e9c11a881b070e02cc1a989c306aa0db470a80091c262d0c1f888750d2a0edc4ea8849145a03c421f80fd01f610d459d8af111ee13da00cc001000e2d0c03c819f168a02cc00e8b1f16fa00f400c802913122f0c13282611676187401186a70d3e199402183b28047006401e8b45003a2df45a180291786043c460800900ea02cc709819f0045010e0d785ff1ba900a600c803d168a00745be88c1001201d40598e13033e2d0c70c8cab0047254c0114019807a00045a2801d070e02cc00c8c4706c6002403a8e13000e2d0c03c819f0c7a18dc1248a5300b613947188e6b04d60a442858b3b021a16740c4849b12a6130438e802919d231f421f86e2807b00040598e13000e2d0c03c803d0c6e294c327864d1cd619c201ec01d168a2c7c5be8009168601d4059819f007a036c5ce898904ca0ad201ec009168a006400e8b7d07e22a3c46080551686230403a89e707e9008e0578ac11bd1007600c88c1001201d45a280b31c262d0c00e802311e618e44a9803d14b6298402189e91092279c43c884b1bd20ccc19a4043803200740118b431182002403a88f312a600f45a283f1151e015201ec639168623cc0048b450166384c0cf85df14222b0405740238002036200ec03b16890066000800900ea2d141c380b31c26001c5a18079033e001402f89b302aa104c50f82670ace1e9c43884cd09ea1574586800f109200641cd839300ba1a5457889b3118204445254019820210fc07e843516762bc425681ce801f2d140aa83870aba067c13387a7079a0f6c21f8407020100260008b45070e02cc709819f168600142c7813906ce3adc21e881b1182017c65b86dd104e055450f8267120223f4481856717ba192c4a9400180022d12001c5ff081500065a18b31016600241b7835f07160e4c4e18ee913ea2d0c0cf823d005e00040018009057202cc64d801d16863ba429283ef033e0024059836f06be2d0c35d83a50fb20e2c774883111fe095c0e788f3090d000e0cf800901662d0c15c86bb074a1f647748c9b003a202402281ce80032cec1a281951a4a0b6400083af1182008c0188b3b032a0b641d7819f1d5a3ba446080011a4a0d14127823d07ce0fc40fd8077007a067c00c800f18960a74296828b0b0e000c141898b035900f640d874919ca20c457883c90ede0c0a011c03d0032003c236829d01fe0a2c28b80d70046262c223403d9d5a23044e1881b0e9233944188af10606209c30988f3149500be31e86391145007658781290c7a228a004c315062e00245db8b44801f2cec22b812c8013002418b800f005e0eac0cf803d0746125411e80b3185209ac00e887504ce228c31c836f072e2cec1328319077e103453b8b0f17d201a45428b9b039a040c3d0866118a900f60598c2904ce228c00e863904ca187c19b8069062e0024007802f075602cc61488a3003a18e41b78293072e2cec13582570632067c35386a30852061c024806f150a20540988af515d22e6c26b862f08860a2461d8501168a15a437688e50dc6013a00ec3170012003c01783ab10ea2cfc01e899f003900f64018b42803b02cc6148267062e0024007802f075601240218b3f072e2cec13288a306160c640cf853d003a067c1498c2904ce0e5c132883501d22d142ac8639007a1344089401d8c72283418b800f07560c2c18c8b0f003a247c5e6404994ee0a8a021c57f005d00f659d8289187614a456584290a523b745cd870900fa2442017c397005e2cea004c39716760024017c6bb168500260598c2904ce2d141d28559001211441cb8b3b04ca228c18583190c7233e4587803d006a01bc5a180f5005d00f61858397167602cc614826504ce228c31c857f161e2d141d2855919f210a418b8315024e095c18c819f167e00745748b9b0eea1c242218b4311ca1d4c6a786ec805f)) (q (ReplayFast.packedGroup 6 0x17c5a28013148e184c08886050d460fc431a8a8f14ea06d2009c017002200343e98007168601e4002800900be35dc0cf8b45000233d40a5815d0c7a359404484510d561a047098f4500321c2413986ff0ee20a242ff801506a6004c4e18f5708da2a3c59d8d2114322db200cc19f1e8a2d147098001000e002434086ab002200343e98b4300f2001402f8d77086a234463e8af11eae0a441448619189e1bfc00988c100c2076200bc0050002006473c800900be15fc00687d3033e1aac00b854b1316230404d8054802f00146d7800119ea32145c48ce100a6299c39a88870a7600246bb877f09be018c5a2838700be15fc7ab8f45033e2d0c33f8f0704223b7c10282f31aca0ddc1268d5107d2022c1068e7b1c9237140a64015918201842b54013800a36bc67a8c85171233840298a670e6a221c1cf82f311360e1c3ea8b430cfe3c1c76f8ee7040a08dc0428e79155a17a474e8df1061a19b2008c00d000e2d0c03c80091aee067c0008b450022052c0ad815d0c7a005422886811cf2200c6028a630026067c5a28387168600042228eb704b6003c63e81e3016e01c42a986ff0a5a152c2eb401380260a2404e85ff0e121c7402b843512a614844344011801a0014004805f033e2d141c38b430002004475b89ff075e0ec462e85ef0b1e152c4608e3d1d8a02ec1dd8695022100465a28387000a002402f857f001a35dc0008cf5190a2e24670805314ce221c6d787351686006c1d783b118ba17bc00c8e790a7600546a88d3707761524050801706962bbc59d8dc50cb603cc528837b1cf62c6c008401b968a0e1c0068007168601e4002800900be35dc0cf800116ee0f6c43a83bb0d02005473c8803133e004c52982890bfe0cb4154805717e2076200bc0170d31006600080090bde2d141c3800500be15fc0068007168601e44cf80191aa234dc3b183bb0a9202846788013051218646a18a4512a6005c0ec4019968601e434084e514c612fc60284cb0026195a00bc2ed0bf9005600286ab1aca36bc166865b16c5004e2a2850b118e2d0c401899f140a282433d400d800e2d0c002800100f2276c34082890a4e102c2f987231836275c724881b138214cc3bd82150bae003446d85cf0dd6319c493858708f60e642148a2115ea259c59d82030eb100360d086e88013001c0048ece801711b46fd4009833e002405b8015002600345a2815516860004005854b136e1cac1e88227167609942958bbf0b8600840c7400b8e56002405b8b45062e0d4c4e18015002600340aa83d11676206c5b6400980122d140aa819f070e2d0c0058017003200ec710801b168a006401d8017001602e4192835305862cea00dc6bd18fa0ff47568443087e006c2a6801d070e09a401380bc803b08bc3d880391c5e316405383ac803708442d54019800e3b3a00bc0071d9e00146d7800119ea32145c48ce100a6299c39a8b45081200ec6f88dfd110a0e1c0aa8f451dbe0c2c764831500163c1c3e98009168619fc16784f5083e019c15882b71eae1d7c10282c51cf1002e5a281551686152c005830b06a200642048b570076008400b4019800e3b3a005c8c1131626dc5a28155033e152c00480071686006c005884913e5002e00c819f001223044c589b7168a05545a184451d6e10f463e80b909ca02945df800a803301d40cf8b4502aa152c5a1800100762efc088801701721af4756816d1c5e1ec400c401b9036007400f83a5075e0ec462e84e5130638bc4a9801b1d6e09ec34a800a8043044442489f280372d140aa854b0002139471788c1131626dc00d881b033e00245a28155070e2d0c2568111180a2cec2ae83f10d2a265c07d8407047e08d407c401b802e011c00d8b3a803f2d0c5a28155003a206c460898b136e27fc4188ead175601d4578810b1bd2254c3098a3e803b21244188bab15e2236200cc1a5016208ba00bc8c113162d0c27286531c5e2cec0a381d88017044456d4009918a0004004852b15ca2d140aa819f10362704499800b08522c64084830480172b945a28b4313ae002a007c9fb070d002e25383c68013002453b8b3b168a05545d584f502a20ebc76080168013001c0058b3b0011002e26c834e80132d140aa849c800300040028b43000e067c0048319001e007402f8349004a00a44a9802314ea002c4a9881b15de118c5f6861512be392c17a8a4a8017002c4eb83b480170004002801d00be099c5a28b3b020e002418a8317176e0e1c1858319001e067c1a48025005215745a189530f4e08fc40d80b309ca001c03c801910ea2124514800b003e07ec742838b1c0e008200cc001000a007402f8267168a041c0048315062e2edc1c3830b0632003c00c819f06920094014855d00461e9c40d80b309ca001c5a18079005a21244ed8a211a8a09c46318e150fee26cc302875510e21e1433340298012206c059800f06320c2c5a180371c0e270c34140258002001400e805f094e2d12011c00f00022d0c4a98b4500120c5418b8bb7033e001400e805f04ce1e9c1a4881b1d1a36bc67083d9013e00646b283790e6a02cc27287d3000e01e44438f5700460a3c02884c1004a03242ff89db0ff6129451c402585120084231844b06e2262c7038b3b1b8a39e437683930cb629446f186271ab600a41858ec9168619fc1c389d517560acc2158f451d42) (ReplayFast.packedGroup 5 0xbc05485990b221654272858902b60574509845d08a2134c59f87bb14c6270c14182e90bba175c72d8a050cf219bc4918ec68027289459f836f1b0e2a2418a831713862edc019801105d22e7c1f88695076e01040354011800e02a418a8317176e30a418c8af50d461aa46538adb0e122b3c5648aeb13c22cb451480f70069003e001800900160004003802f015226dc007893715ea0a0c52d8a61002213943d481550ada29cc3f04011973e1614082400f9182262c4db868f0b020412006c009000e00c40cf823d092a18142ff828d0852392c400800d131623046aa86ae801b10a41468001000e00c40cf823d0152003459384a90e12278406984c903aa0ebc1ab86bd0a2e03445db89c31046243c2c58c28801b0c642058e1306aa134c0698a130e121604483400b800e00bc05485750aee15cc2bc85490a96151c5cf88a315ea056c0ae893708ba1a3c59f8b2f0815000e0048007005e00042e58521024a17242bc85470016000c01b400b800e15dc2bc8a25006e2cfc18c8d868013001c0188199092a0c2c21e819f047a01dc1b580a900023adc1ac8b4d0a960ef44a9800901c6204c4078beb185a2304177400995ea0a343098ca4800f001c05b854d0362002c4628b43158200340cf8b45070e00040078ec51c5e002413287cf0f7a1ec43d7833f045e2edc14388790f922f72004c00701722d1405b86bd0a9a06c400588c515ca0034002800900be067c5a180011d8a38bc13287cf0f7a1ec43d7822f02b62edc228829f05422fac3e4802a801f004400380b9168a02dc35e800b15ca0034002800900be2d0c007801301c60d2a009c953051a0eec3028ef30e39004600080070a9a270410a4007801623145a18ac115ca000400380df019e172c2908511127604942308e38800f001c5a180790012067c5a280010026028469b80110c7a18dc2f7871680272d0c0058ae5001a254c007881b17d500462a88acc801f002c002800900be2d141d2870d16f1002e00680050012017c0cf8b45070e2d0c000800b1d920c2c75b825b13fe003c1d783b118ba163c709854b118238f46b480110a96026a008c28d077636c468c811107e21a54449815d0159002e0068001033e2d0c1c3801300221f4c1c380050012017c3ea8d771b5e000467a8c85171233840298a670e6a10bc42388851bfa0adc6b2889b0d560c343368e9d10ba068c7a280b9168a1f4c0cf8b430cfe00540ad845100163d5c0428edf1dcd00567a287d3000a002402f8b430cfe15fc7ab80851dbe3b9a009c01306163adc12d858f1c26152c4608e3d01de026c1a54013968a004c0ad8016802700345a18009000a))) (q (q (ReplayFast.packedGroup 4 0x5bc4c4854d002600045a18b450012055431e814b173a29d467c8c73034209940598988802727042e6801d0146396c3b640099686000463981a1012e002400980090972036c06a8b43000231cc0d08097099e173400f854d1bae338c421401f8012133c5a18001012e31cc0d089c101b6035462b8d471342176c00187330ef221bc6a64013881e38c40598541167500264e080090852000440d801280132d145a18001000e18145238d2113aa22ac004401d818a031c39184d50186294c0518c148037033418c8ad0803323145a3401795f62d1a00acae9168d004e0608b46802314945a3400f86422d1a006c153168d002e5d68b4680130ed45a3400793ae2d1a002ccc31675000e002805e80032d140018001099e036c06780d5000e02a44e0800b02b605743bc80091d8a11c42a5845d167d002e003823d01520004451894b175d000e5a180070152000c004c2650f86121a001c00b0002001c0018ebb0a9202a40a584e5001200bc11e8033077a2714036800d001e0f0c043866b07060a3472588b50add003e59f836f007e0fbc3b182c90fc21c5443d400b800e02a400480031d7615242e4814b047a00cc01789c109b22cc41d980111b0d000e004800300160004003802f047a02a4006800f0026003c0018009001600340008953000e) (ReplayFast.packedGroup 3 0x1c8a005c6111675002600180a916761f2c00a8009027e11ac650863d02f500160038b3b0f96006400a80130016270400780050f0e157c2ad8173002d001e001800700222cec00d8ee880232d0c0088b3a800f2cc45a140018002001a00cc00100310056000801480230004008401d8002025a007c001001d0036000800c802f0004262400b8002002a009c001092d00260d081910e51001e62b8acd0e2a005a001c013168600045a2800902aa29d4001863d18ae31cc237800710362704263801d01461c54557895300f204ac6b98b2080272d0c0008b450012055453a80030c7a052c63981a1019e33e46268b9d04ca)) (q (ReplayFast.packedGroup 1 0x2d0c00e4001800a000c0548191047a30ac114822d0c7a099453a89c100010016006800716761f2c00a89c10a5600640028edd091e0024005824b001e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000a080000000a000a000000004000010084004000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000a080000000a000a000000004000010084004000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000a080000000a000a000000004000010084004000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 86, 91, 100, 122, 157, 159, 173, 175, 207, 213, 215, 231, 234] 0x48000a080000000a000a000000004000010084004000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
