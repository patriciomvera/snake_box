import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x112a23)) (.fork (leaf 0xfa1b43584d) (leaf 0x149862))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xeedd63aa)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb7d68236)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122e3e272)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1021e43b839) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x109e0c264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x124818)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1418d2)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12f8ae)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc7d8830e)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x132e5e27c)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17a2ec4e89b)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x114621440)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xe2dbe37a)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x148e8a288)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x85)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12a64d276)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf61cc2d853)) (.fork (leaf 0x18628c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x134838)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdd5b324a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x142e7e284)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xea1541a815)) (.fork (leaf 0xea1cc2a835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff260)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x122814)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x137e6827e)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3cc728e3)) (leaf 0x11218f)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe7dc8250)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x14f69728c)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 6 1 2 (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da1b42682d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12c828)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbcd722e2)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x126645274)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xea1942a845)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ce12266)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12589a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1428d4)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1005f93f0)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xcbd9031e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x134e624c2)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be35c678c7)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11762726c)) (leaf 0x3a43c86d0d41a630849052))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1288a0)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14c69128a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 4 (by decide))⟩,(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x79072)) (.fork (leaf 0x1e61ec3a873) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfb5ef25c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc4581300)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13d84a)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023f44087d)) (.fork (leaf 0x13623445883) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x145e84286)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7a0d416825)) (.fork (leaf 0xf21dc39837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105e04406)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x123816)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13a66d4d8)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11a804)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11ee36270)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xeb5cf252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x153ea028e)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfa1b43284d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf0dda256)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb9d6c236)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x124e42274)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc1c837)) (.fork (leaf 0xfe1ec3585b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ae0e264)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd8daa248)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13e675282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1322240c809)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xff5f725e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc9d8c240)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133e604be)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ee39c5b8a7)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x115623444)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xe3dc037e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x149e8c288)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 2 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 7 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x5602c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf95eb25a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc2d7e23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12c651278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc33863)) (.fork (leaf 0x15226444809) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x110619430)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x144e82286)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xbe16c0f81b)) (.fork (leaf 0xfa1d42a835) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x131832)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd1d9c244)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x140850)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xb1d5c2b6)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x138840)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe95cb252)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x14785e)) (leaf 0x1141f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 0 4 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023e470881)) (.fork (leaf 0xde1ac3384f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11d88a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x128649276)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbe16c2784b)) (.fork (leaf 0x14622c41803) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x10de14266)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xdc5b124a)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x141e7c284)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d439835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1025fd260)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xcdd94242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x136e6627e)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de3ac678cb)) (leaf 0x31c3385709e12023c4300e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe6dc6250)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 12 5 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 71 [72, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61dc39853) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xfc5f13e0)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc658523e)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13065927a)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1be33c4f88f)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11361f26a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12781e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x144858)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee1dc39837) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1328b4)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd55a3246)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b66f4dc)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb5d64234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1398c2)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xed5d3254)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1566a5290)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 10 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023e47a8d9)) (.fork (leaf 0xda1ac2682d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12b8a6)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb8d6a236)) (leaf 0x115197)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13a844)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xea1cc1a833)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d264)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd7da8248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13de74282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfedf625e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x120810)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13365f4bc)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394568a5)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xc214426849) (leaf 0x114e22442)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xe35bf37c)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14968b288)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 14 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 43 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x87)) (.fork (leaf 0x1de1bc3382f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf85e925a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11e80c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13c8c8)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd219c32863)) (.fork (leaf 0x15224444809) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10fe18268)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12681c)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x143856)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21d42a835) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e00260)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd0d9a244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13866927e)) (leaf 0x1ea39452865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb0d5a2b2)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11be3026e)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x129822)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x15069928c)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 0 2 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023f470881)) (.fork (leaf 0xe21bc2782f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x10213d) (leaf 0xf3de0258)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbdd742e6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x13b846)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xa213c2684b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10d613266)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdbdb024a)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14167b284)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1308b0)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x121892)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13f8ce)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee39c6b8c7)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x117e2826c)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe65c5250)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14ce9228a)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfbdf025c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11f80e)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12f65727a)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2b44e88d)) (.fork (leaf 0x19623c45883) (leaf 0x63e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x111e1c436)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x146685286)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xea1941a825)) (.fork (leaf 0xfe1dc39837) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106e06262)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd45a1246)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb4d62234)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11fe38270)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12a8a4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x148860)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 1 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da1b43284d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf1ddc256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbbd702de)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x125643484)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xba15426845)) (.fork (leaf 0x102a03) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1338b6)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd9dac248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13f677282)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19222424809)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xffdf825e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xcad8e240)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1346614c0)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc5a8b3)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x1368bc)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe45c1380)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1458da)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 22 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 14 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x6704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14c868))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12e8ac)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d653278)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023c440871)) (.fork (leaf 0x1922a444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x145683286)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1422741081d)) (.fork (leaf 0x1ea1d432855) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105603262)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xd259d338)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb2d5e2ba)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11de34270)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xea5cd252)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x152e9e28e)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x20238460881)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14b866))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf5de4258)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xbfd782ee)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12964b276)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x14624c41803) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10e615266)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xdcdb224a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14267d284)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xba1540e815)) (.fork (leaf 0xea1cc32855) (leaf 0x150870))) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe260)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xced96242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13766727e)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d239c728e3)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1378be)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xe75c7250)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14685c)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc31833) (leaf 0x14d86a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc758723e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13165b27a)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2d44e895)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x113e2043e)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe25bd24e)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x148689288)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1021e43b869) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10960b264)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd5da4346)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13be704de)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb6d66234)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x121e3c272)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xee5d5254)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 28 4 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e47a8e9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12b826)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb8569236)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12363f272)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x720dc1a833)) (.fork (leaf 0xfa1ec3985b) (leaf 0x154878))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x109e0c416)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x124898)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13d673282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x168eca592))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfe5f525e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc8589310)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f27c)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x17e2ec4f89b)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x114e2226a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe35bf24e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x148e8a512)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 2 3 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7)) (.fork (leaf 0xde19c2782f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf7de825a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xc157b2f4)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13c848)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x20238440861)) (.fork (leaf 0x13224444809) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1348b8)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xdd5b3364)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x142e7e4fa)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7e0dc0f817)) (.fork (leaf 0xf21d432855) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1035ff3fc)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x122894)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x137e684ce)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3ac738e3)) (leaf 0x11318f)) (.fork (.fork (leaf 0xb215429845) (leaf 0x11b62f26e)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe7dc838e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x14fe9828c)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xe21bc3584f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x12c8a8)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xbd5732e4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x126e46274)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xde19c27847)) (.fork (leaf 0x1021fc3d877) (leaf 0x185703604))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ce12422)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdb5af24a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x140e7a284)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xda1341680d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x130830)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x121812)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13f84e)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de39c678c7)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11762744c)) (leaf 0x1111d3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xe5dc4250)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14c691520)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 29 4 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2102202402803004)) (.fork (leaf 0xf61dc39863) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xfb5ef3dc)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc4d82302)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13d8ca)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023fc4087f)) (.fork (leaf 0x19623445883) (leaf 0x2bf))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x111e1c268)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe05b9370)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x145e84506)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15a29416825)) (.fork (leaf 0xf21dc33837) (leaf 0x152874))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106605262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x123896)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb4561234)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11f637270)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12a824)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1546a128e)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 1 2 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023f4768dd)) (.fork (leaf 0xda1942682d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf15db256)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xba56d236)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x125643274)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x20230440841)) (.fork (leaf 0xf61cc3585b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ae0e41a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd95ab248)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x13ee76282)) (leaf 0x1de3b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xff5f73ec)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xca58d240)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13466127c)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2ec5a8b3)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13683c)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xe45c124e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x149e8c516)) (leaf 0x1ee3d4798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 14 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x5702e)) (.fork (leaf 0x1021c428831) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12e82c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12ce52278)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xf61cc35863)) (.fork (leaf 0x19226444809) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x110e1a268)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdf5b736c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x144e82502)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13e26c0f81b)) (.fork (leaf 0xea1942a835) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1318b2)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd1d9c336)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1408d0)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb255d2b8)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1388c0)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe9dcc252)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1478de)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c470881)) (.fork (leaf 0xde1ac3382f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf55e3258)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbf57723a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x128e4a276)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x18622c41803) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10de14426)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdc5b1360)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x141e7c4f6)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7a0d40e815)) (.fork (leaf 0xfa1d439835) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1025fd3f8)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xce595242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x136e664ca)) (leaf 0x1ea3b4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3cc6b8d3)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13783e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xe6dc638a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf61cc31853) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfcdf225c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc6d8623e)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x130e5a27a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1de33c5788f)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x113e2026a)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x12789e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1448d8)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x620bc1682b)) (.fork (leaf 0xfe1dc33837) (leaf 0x153876))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x108e0a264)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd5da4246)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13be70280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb6565234)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12163b272)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xeddd4254)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x156ea6290)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 6 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x10ea1b)) (.fork (leaf 0xe21b43284d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf05d9256)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb956b236)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x13a8c4)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xee1cc1b833)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10a60d418)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd85a9248)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13de744e6)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x120890)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e6027c)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c578a7)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11562326a)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xe3dc024e)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14968b514)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 2 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 43 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x4f01e)) (.fork (leaf 0xfe1bc2782f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf8dea25a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11e88c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12be50278)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1cc32863)) (.fork (leaf 0x19224444809) (leaf 0x2b3))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x110619268)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdedb624c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x144681286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13a26c0e81b)) (.fork (leaf 0xfa1d432835) (leaf 0x151872))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x103e003fe)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd159b244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1386694d0)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb155b2b4)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11c63126e)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1298a2)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x150e9a28c)) (leaf 0x3e83f07c0f51c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 0 3 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 45 7 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023e478881)) (.fork (leaf 0xfe1bc35867) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf45e1258)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11d80a)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13b8c6)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xba16c2684b)) (.fork (leaf 0x12622c41803) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10d613424)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdbdb035e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0xf21d439855) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x101dfc260)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xcd593242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13666527e)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be36c678cb)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11862926c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe65c5388)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61dc39863) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xfbdf03de)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11f88e)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12fe5827a)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2bc4f88f)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13583a)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe0dba372)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x146685508)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7e0dc17827)) (.fork (leaf 0xee1cc33837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x107607262)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd4da2246)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13b66f280)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb5563234)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x139842)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1488e0)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 1 4 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xfa1b42682d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf25dd256)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbc5712e0)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x125e44274)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xda19426845)) (.fork (leaf 0x1021f43d83d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10c611266)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12581a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x142854)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xba1340e80d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xffdf83ee)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xcb58f240)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x134e6227c)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2ec5b8b3)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x116e2626c)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x128820)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14be9028a)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x6a054)) (.fork (leaf 0xf61d439863) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfadee25c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc3d802fe)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12de54278)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e440879)) (.fork (leaf 0x11e23445883) (leaf 0x2bb))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xdfdb836e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x145683504)) (leaf 0x1e23bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea1d432835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105e04262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd2d9e33a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a66d280)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xb355f2bc)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e635270)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xeadce252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15369f28e)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x5)) (.fork (leaf 0xde1ac2782f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12d8aa)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc05792f0)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x129e4c276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xba16c2a853)) (.fork (leaf 0x18624c41803) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x10e615428)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xdcdb2362)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13a2540e815)) (.fork (leaf 0xea1cc32835) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe3fa)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xcf597242)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1376674cc)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728e3)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a62d26e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe75c738c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1468dc)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 34 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11620c05803)) (.fork (leaf 0x1e61ec39863) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12f82e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc758730c)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13e8cc)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c4f897)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xe214427849) (leaf 0x11462126a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe2dbe24e)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x148689510)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1622b41882d)) (.fork (leaf 0x1021e43b859) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10960b414)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd65a5348)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x141852)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x11b806)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12263d272)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xee5d53a8)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x157ea8290)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b6639846d18e9096e641825b1909127641384d10939127e3028603044d125e3648496893b209c320850f0a91126e315850f0a51126631586410a1e186224bc6c7044d062e0c5882a89270e6c448839c891f06d42474213842608b2247c45f08a11236320861889031b34113447f905a0ab444982a8855b0ab4416447d84da099c10f4473872e0e7c04f83c70455082636b82090db911be09281ea88cf20ac2c885ca88cb08cc2be8578885b19cc36b442b8dbe235436e4185830a20aa212c73f0e82089a210c82d0d261ecc35142dd85ba0b7c10f441d88ee106e04881e0882b16443a08578882720ac2e888c70b9910460f5887903cd1006354882c87f70b54168821e87f309cc18e43f585b60b6410f43f385660ae411543ef994a32d2188c31116050fb61888b0087d70c4457f43e986222bf21f3c31115f509861308a1c87cb098450d43e384c228621f0c261142d0f6e1308a1484cb099450743d184ca28321dfc26514150eee1328a0887730994503427d84fa27c21dac27d13dd0ece13e89ec876309f44f543ad84fa27a21d5c00b13c10ea6161898a874f0b0c4c443a58586261a1d1c2c313090e2609a896885470a8c4ac43878546255a15ec2bd12950b9615e894884e324ec172827112590e16172892886ef2094281436f904a13721a9c82509b50d2641284d8868f19d43b5431d867e0cba18cc55f0ac220f218bc0e3104d0c4e58a8677162d0c4657b800115f106060c0882a861f1ed43d9882b00aa20b2170c7430e8a089a15fc16b0b6500de145803705250a8641485b1116a16ba142c96112c6022e045882e84fb279411989e684cb280c50281338b2e04cc415426393e621cc4fa4261942208ec509413793a2273c43689a4819726e406589ba8017002c4e589b91376097c00582830586272c09b897b1316267400582c3026a272c09b89cd136226cc4d2899913120c3c4bc425f931e21ac4c84137937626e44b8886512e5002e188813705862634141897f057e25bc151895f04c60984132827d050a097c0058cb3196223ba005c00b11f9097e12f890a850b0a1448a427d84fa248a132c26512650986130894284c70a844a8413785860a0c09a82a3057a26844d1898f1322262c4bd897d12e225cc4b5895912960b841388263125624b4493891b026e2462170c93b126a24dc06782e086230b0c1418135136a26dc4d282e7133a262c4be830f92d2258442f896285cf26944c7886713210b961728917045e2462172c26312350b8629e88268587260411c8982850704d415f896c826b0b0c170828304e2098c49e893f126e24ac4968927123604d448c42e1857a2532161c2a312b50afe15f82bd0542253a15fc2a312b90af64a28003128d0a8e4a9823112a90a8613082831281098613282611261099613e8265124109f6142827d12250a1614282a1196232bc47642a1801623ea142c25f12110a0e1308271125d09861328261123d099613e8265122109f613e8283195e32b44754283801623e213ec25f120d09c61308263123909861328261121d09961328271195a32ac4744271801623da132c25f1209098e130890d04c609946548ca711c9099600588f284c7097c480426184c2098c6558ca911cd098e00588f484c3240c12fc82311fd002e40f88f080130024459800a84bb0024458800a84b70024457800a84b30024456800a84af0024451800a800f0024445800a800b00144268006847700144258006847300144248006800700144238006800300044228002846700044218002846300044208002845f000441f8002845b209441088388457208c40f8836844f20844128834843f207c4118832842f20440054215901e002a109c687000d08463418006841f19f400342098cf6001a102c679000d080632d800283b7196400141cd8cae000a0e5c6550015071e329800a8387168c00341c18b42001a0cec59f000d05f62ce800682f715dc00141678aea000a0adc509000d05662838006828f13d4001414589e6000a0a1c4ef000d05062758006827f13a4003413d89ce001a09dc4e5000d04e625a8002826f12c40014135895e000a093c007095a0012091c00709560012086c00709520012085c007094e0012082c007094a0012081c00709460012080c0030942000207fc003093e000207ec003093a000207dc00309360002075c00309320002074c003092e0002069c47f0011032613280048187098c00240bf84c2001205ec25f000902ee12e80048173096c00240ab84ae0012053c233000102960a380048147051400240a18286001204fc1410009027609f8004813704f400240998276001204bc1390009025609a8004810b040c000407f81fe000203bc0fd000101d6053800480e70294002407181460012037c0a1000901b604f800480d70274002406981320012033c0970009019604a800480c701dc000406180ea000202fc071000101760378000808701b4002403d80d6001201bc067000900d60328004805f018c002402d80c20012015c02f000100a60168000804f00ac000402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf841dd83b113f10b9650f8a22850b0e8c2e08285070e0b941c285d686bf1c6c413835f0e2e20b211ac001052600dc2b9823482ab08c40488562820f08cc0aa812b020d15ae41485d90b6915a60f781150ad615a2286c22f0a19166e414803f0b35194e11984da8a7b08c42b144a7824a14f2004c009094d19362458796882b08943264175846610520b9c82902e621c40ba40e788a2228422640e381c6039a054c239015117362e6882a8b9f173c41545b38b6620a2176c2ed105d192e000865c89231a8c416425d84ba12421bbc09306ed192600082348c8b1ab4416463f8d4a20b231ac6a7105917fe119810685d70bac41742ef85de20ba178c2f1105d0bd617a882e85e70bcc4174079846201e22d8c22f0061061e0c3882a829308ec0a44183830620aa0bcc179105105be0b788288b5705d4414417782ee20a22bcc2330af108a60038228854f0a9c41645518b6220a22a7c5ab1051153612e880c855f0abc41642a5854a20b22a5c00910250386070882681bf037c41345498a9a209a27bc23109ed12562a888268767152441343a58a9e209a15ec54b104d097e0048494815f0ecc05789d9026e273c4e889db0aba26ec4df89a9057a263c28d8990815f17fc1d289bb1372097c1d289b90bfe02bc15e89ab13260e8c2e08285070e0b942eb8385124a2144493425f934a26a412f82bc815f263c05789908c5b2ee42798bba8c2318ac280417182e220a2307c0b7016a087a306c82b02aa04ac0c045dd94a6177452a460b87fa10343da879a8c130db410f40e581ca209a209c82b082605f42ec822c8baf175c49c43a5874a270a236c46d18f118062368c768bff0e944e24285850a25922e0c5c112e917a63d6879a858709cc13b826905861e4a2f2cc530f6e31522edc119014a075a299cb6905762daa293caa10c1a2a8a05dc28b01760a3226ac5e1035a08b425bc00504550eae56e822515b50e9e5578ab115422a8c54a8889151901fe320861480ef01fc03b818087130924176435180ae1354413433b8f4e16b20c4c18910550cb619988970659012e416826906ae012a17fc7bb05cf01643c942c38f7620b2155c24908d60e5a141c24908ba0e5a13ec33b06a20cda132c41f029e0fda112c265044a191441542658c92209a131c82b0b2a140a130c2ff105d04d6155882c81970da41fe8396818f08bc25b400b84c6176c13082650546280413e83a70712002c09a8283058627844e789e3131e0b9c063899113a2149c4b140c792d225f40658991131e27444e7897112e6031c29988268197262c4bc8989133e26c406589c687130e244cc83ab026e26b21d3c3ab026e0e9c4d889c90016278a2edca1f1451098e51e8a3b0bb628ac1318a2c8bb70a8c4fe83d107ca0ed650f8a2685470ed42ed83a513920a8c1d389b28bb7277c1d289c3137226ec4ee89d110de273a1d2c2a3135e26b417382bd84e22652151c2710712266a138c3a50bb6179415182bd0bae09c22f2c28512cd176e2e089768baf176c2eb8827126a135449b45db905a176c2eb8827126e134c49a45db905624dc02d89348baf24d402b89368ba72ba40038aea8ba32c8c0028b248b972cc413b8b3286b7172c4138be906b62faa2e5cbe90e362faa2e4cc49081a312a2e3cc9504ba325a1d4cc9d0012327a1d3c389133e0ea42e0828312f50e261d385c7050a0e222e3c5c112f1170e1b084728b8325c404989728b7f273c4e8856d0ace08b22decb6316ee2de45b48b6b16ba22745a945bb845a16e611c822a8b6b12f42d945af800209bc2d745a78d62169a2d7c23f046916b63cd88d90f2916a619f882e879f30b41e78c2e8b4f1ad411645a58f4e1e62286c50d097612da2d1c1330126182c0f045a18d1a1a4c197459f905617340be8143045906be0d7883a82fb20ac281817d0b99167616782c90455166e0d6816e8b33019403481d2809720b41f9822b009611fa2cbc72f0e62089a2c7c5ad1051161e413854b0ac2160e2ab822c8aef06c40d9821e81870a4c01b839f072e030c04f822a8aeb18b410688288ae702ac115456f907608640f681e68ad721840eb456983de04540ec4565825e07822b1c1b300f101663458691044d015e02c805710550f1e1ff836b072d0e061e383c904550dfe1c0837f043d1586413854b02b215222afc3f30519084e37082130dad14f60f781e8812f07840f380970a3f07c4115450b8f5609241454509985a1e04617450783a6216c0eb45038b9620aa26bc3c9022e0e7202cc05909ae20b2240c6cf09011406301861689e318ac278446d88da20ba27ac62b0c2d13ce37586e7045913c628784ef8c821862276c46b05d913ae43b818689d31cec39c822685530aa441644e794b229ba272caa103ea2a8a26ec7f50d8e19cc37088bf0db5039e073882687ab0f5441d44db8afe15e212ccc5d04b2317a109c15b042513666168c2f0f0e1e24116442b8e1a10aa071c82710c6038a198c331113e0cb2049c0930a02209a261cb8d1741095e5fa825717ed12be63f84ae896b117c22644b386d2112a258c82d083e0aa212dc25b191112be12d8c86895b1dec3bc883c89571fc43f5883c891f0d8c24744a98a9a22dc2a744a78fe2191c40941c1905216b40e085aa894b11840da844e894717cc2bc44a188c2113a247c477091d0f2e61683cb185d)) (q (ReplayFast.packedGroup 6 0xadc41d47cb87e6094415747c5905a14cc5bb467d8a662dca1c2c5e5184e0b94364866f0ac60a8e12d8667095e1f12005c5cf0cfa0e1451f87c90546002a1c2c38500151f260cb8a2a87df300439e8c02850b1f2414284bf07dd1f2641483ef008a0a123e3cbdf069e2f723e2cc9307510a8e15180ae8f8710641fb47b98bba28b2107c20f0ee51cd639a882a88cb089c274859308c91ede45e852a8f5f15642ad883c8f57209c11684c70b0d0816416882b0f7613441024791904e155427c85488f1b19d43bb47858482094e1298648869f0d3c4174783807216c2107c20f0ed51d9623b845484231754116415b8dae0844370815b04590b9661a8c370796307461042cf859e0a220d0ca5303422952138c5dd1482171a09bc271026e0b923b1cb730ec32d1c5ae45e394a6178c52a419794a6065c52a47318e6220b22e7c9f5023a27ca0e1c82b0b161dcc0e185ce8ebb304461047498e9220aa3adc3b507c91d6653c8a808eaf046c1ce4755850209ec10f4635905a18d446884008ea72e445cc43c594a6177c52a424b960a092c58343c3878a0f0a3a8c6e102b61b5a3a4c5950f6a098c09f85ce8e8b15e4113474397622f123a0c357104d095612a8648842320b433486e10422191239fc6690c891cd63da82628e67309461a47318cea1ecc322426184c208aa394c6cb0ac6096c33383b5095e0f921e1c3c310750cce1998899065d1c8e5408a948e43209c2aa84fb0a911c7e230844a8e370ffc1324717816202cc10f41e783ca21dc0f347138aea186a2cfc151043d08162488635040a167a1b3c36706ca087a096c10f025a17fa388c10f029617fa387c7bb0f251c2e146888f05211c0e3be877f04591c060a784f5105113ae4148193007e05ca0c2c82b09d6061237dc7a70f3d18261b586088deb046c2058249055622941ca46238c72188c30c46e7847a1922371c82f08c2020417646d5807216aa369c2410c911b3e09585fe8d9b0df41bd821e8cf705bc43d81708ccb063c0c9822a8cc7022417645ab8492102c145451d905200fc0c985aa89ef147427b4201869e20ba0e6c1cd04021daa330cc0f183d0fa66028be107d1197e5de8bce8cbb2e545d7465b972a2ea232ccb6f1709195e5a18b588b972d0c5af43e787ce172a32acaa7157517b65538ac08adf15bc54845d794fa2a422e9ca7d152d0f6e1ed8a6e806300c452545d19462292a2e4c0311489171e5188a4487770eac3328bbe87570eac3318baa87570eac3308b9687570e1c32f8b86870f0c4c2e98b7086270c4c2e88b5a86270c4c1c383bb07562c32189c31316890e1e2e383870cba2b4a2e3c5c70cb62af22e3c5c70cb22aa22e3c56f0cae2a4a2b7c56f0caa29fa2b7c3db0bae29c222cc88508b611642b743db875a172452d43ad80620f6c523403187720eb4519400f801e0034117805108fa00c22ddc2cf0d661ae416485ba89ab177c0d284d489471cac11985910b02128a26dc2330e6a180c26d45058e3e1412271c7c509c5170640086d288db201c2f6427184e219ea172c271137e0b942e389d6877309c41dc85c11381096612c846c8ae715cc236466f84b219ba365c5730cdd1b266158c3a8d8f30a461d46c5985630e235ecc2918711aee6058c1a8d6b302c60c46b197b20faa356cbb717951aae5da8bca8d532edc5e446a7976a2f22352cb8d17451a8e5b28b7a8d372d9c5bd469396ce2df2343c3e3169d0c4656383108d0b2b241884683953e2aca340ca9f156919fe53b8a888017002c533467d8016299233dc9bf077109c633d8271132d19ee4c989aa875332341d443e599160ea21e8cc8d19210ed66458c90815f02bc5274385815e2932005c0af00162942151c385146902be33d83b507ca0f4405782a313fd19ee1c28a388cf30e1451b43a9991e0ea212dcc8104b511b6638846c8cdf31bc236460198da1802333cc6b0c01096662382588ae7311412c4563988215ca1f6cc3f0ac50fae5f383ec86b72f941f5425797c6095c1ad8bee84af095c5fd4665974e198e5c986619706197e5b685d396ae17461898b4087c72c4c1f143e196220f821dfcb0f077d172e58583ba86270eac2e585d116120c4c58c45d18ba22c9a2e5c5cb16690c4656c831087632b5c1d843a395aa0e8a1f3cad1070d0eae32e83e70ba62b3c1d58ade8ba7174c576465d9572196e5528659951e195e53d865594da175e52b85c994860f6e1d68a2e8773275417243ad8b8e17241ed83b913ee274c1d645c9943e28822e3c9bd0b83264c4d34285924e0a121f7c92505090ea61f783a90b8e326a1d4c3a919450fbe1f785c10b8e32622e0c3a91941096612c8c5b0b92314212cc25918c915ce2b98c590b92313a2b9c25918c5158e2b18c570b9231322b1c25918c10fb61f6835b17e50fb612b8bfe87d70fac1ad8bf087d7095c5fe43e987d20d6c5f643e984ae2fe21f1c3e307d20c4c59043e98ba22cba1f1c5cb16790f861f083e306262c7a1f1c5d116590f862e58b3a877f0efc1f0831316390f862e88b2a877f172c59c43bb87760efc1898b1a877f174459443bb8b962cda188c31107760eac57343bb8ba62bd21d8c3ed07620eac57243b18ba62bca1d1c3eb07460eac57143a38ba62bc21c3c3e9070e0eac57043878ba62bba1c2c38507c602bc4fd83be870b287c51242e585ca) (ReplayFast.packedGroup 6 0xa141dd8bd287471aec1d143e78d760f9a1d8c6bb07611a1635d868486231aec18843138d760c4a1c3c6bb070d23b63ef87ae8b9b19042e648eb85a60cfc2d048e9816e013c2d8475988f20d1a2decb630b79149e41584d10a050e7608c83c907390e9e55783a70a4e1d62473c46b03a11d1e20687470e7a0e5a472ca530bce29520bec82b09a219040be48e196d21ae45b548dd89ca2aaa22dc45b04b9236e34784cf092123663b588dd0ed9234e26486b90c7d19866188c330a1230343304801985a30bc3c48800919f001411648cd81960ff404f48c783de075a462c1d703a608340458528813f027c1cf48bd89fa0eca409c49f102522ee0f981ed107522de0f78129102d22d62c9857887bb10a41ee879a8d772b341068aca815f1aec0578881149102be0578a609103294c52a8a41110228fa400cc2d103a30ba214c4290f6620b21bcc1b106f22002324c883039d093e1278648916720a431384b291630fd438f48af905a01541ab82a4832306540c8883a80e30d7c384833680d708ac28f808700cb01ac0388065015122b619f8249006d229651685d11052297452f8197147e171a448c2691121228e31e850f0c41225e41484bd112d016e0eb883501420fca02bc05b00ae209a44fc08b0a6122762ca87b50ed5226e02280c691330c3c0c04897827e1f9a449c05907a9224619f8336911304641ca486183ae21840ec42f3905e0bcc43082f48d071ed43cf46818d061a045508aa31532222454646b58d2e1e5223dc51b0c2d0fbe1f7847a87d70fac23d43bf87d61ad21d1c3a3077d1aee0578a6288f711ec35d483988f6305a1f1c257177a2f4a1f0c3e104960f8c5a8480587c22d32319c3e11695095e12b880486b72f5c1ad42bf897e0afa214c7b5085220aa106c20d0c6620a23f4c69710711e1628787e884f709ec16887848cc720bc23586628d6319043584587820a161a2acc50f0c72156415e446587fa10342d6412d829604b21bdc10108c9094e1bd82528f8f1acc2ce86b90f8d20761ec881c8fc71f8c415488d8be615f42bc45d18cf21742072c827011e0392445c6970d2a089a442c4bd0e0521fe1bf844a90fb073c08d882890f32f541ad487780b220b243ac4d10a0521ce39e8737089521be207825c8da71b4c10f486d897e0a2a435c829097612ca2c0c5810af1219e3368749045921961b88373043d218e1ab833888cb03f407585f108c9217e1f786b4909f2cfc5a344d38c761a5c42743db875a0f6c2738197147d0c0e181882e80b7016c269882a80cb019403481d490bb1c943d986fa90b72f0442bc80517a2095a42ac01f002e186430b8225119e023c04b48518c562112427c8490c29079e00f80170a3e023c0f341a394a6068c52a40f381e61574413407180de01d40ea406b80d601c40ea484d8a5a22d429742118bb20842425c62b0c4221262fd85f9044d0c0e5dc83031775211e4e889cf01e61f54413452580d614922bac575108b1864467861690872da444e8b6a8cbf197c1f4452580e2074a291c5250a4613a239fc82d0e121cfa420c73b0f2510864168675084105e6414817910a605da41fc615118218721a3c7b3068d20e63da8792906f02fc115483583a201b40eb4833952a2aaa3e2cc350ac516f62de87c48a3f07bc28f445585a6118422a46c388ee06d407342d98d7e1b0c113425385b208f413382528b8711ac12385c2895312a441343d5899e0f3e25d80c6871330b461783cf07a90806147888d051906ae1008389105d069e0d381ab107520761eb822b0f0e2072418c47b1829209644682f0904720bc17a885d05dd12c602a84b090431dd4463876e903f189c30b455f84d6157a40ec0030459206e12480c2903319cc325481783d2218c0f241879056061c42a8188902b044c1cb48138e4e1fd43ee4067862e019c06f43f989160fe20d6cb5316ea2cfc32b41a594a629540d281ad0455160e2aa8582902309241fe828a813b074404e81d4901f090c149480d819208aa259c8290b0a1e9c2a7435188ba12ca02dc05b06a220b2405c3fd05551d9622f87649013089431d81e8900f148424647c7847608b2394c5190c2d1ac6287861e8bcb179439445738bca15ca1f7c7c70d610fa61f787c707d10fb62f283ec84af1f1c12b46798b9e19e21f3c24b07cd0efe12583be87c3092c1f0468784961a1a018c2850b9e00c2057c5cf015d0c4e2e7824b050a0c4a2b7c5cf050a15ba1d5c2850496173c1d54387850a173c12583871709172614285cf0b910f6e2e7828507b50eb62e7828507590ee62e78285077104de2e78285026d19fe005867e8d97179436542598bca0962337c5e50cdd158e2f285628d770fbc35d46b587de1ad21adc7c706b50fae3e38bdb07d520161f78c0688f70fbc60444178a261454113435988f6105c1ac82210912097a401c5130a2a0b82400c12f0bfd1fa631487e88ff305c401a81768fe708ac1c0824507311fc609881e88fdb139455747eb8f421e9441e4587904e042c26285868fcb20a42b584bd0bb21f920e6c5f90bf620ac31d8595039a089c09c82628fd3190431047e7905216cc3f2c8c50b1d1f8e0c1887d03151f6e5b485bb16d51f6641684d10f8212423ebc26f04ea087a3eac9d10aba273a3e9c829097618c42a747d1850a173c1d684e707b6177452047cd856a))) (q (q (ReplayFast.packedGroup 6 0x22421f4c56307da0fa2257c563095d22763fe86730e722272452c8a51279262630e88c30c2d25065ba8940930f143c45e49858d221a2c4814983905629040cb82a28f070cfc19a46018fae1e0a07ac9d101ea273a257c25907da096c30083d1095e0ea22f8c629082e185a07cc9cf01ef03dc07c45b98be20f9a1ebcc2d185e13641ec83d70b711b3e01f892c852f0a5c42946c982961b3a1c2c21d01bd0a3e01c828e82f3215c41c8c25070a1b246088c0d0a1205e24c0c68d11bd25fe41c8c2492fb0114294436f80ae0dba24ac86512450b2635982c907ce12542f8c95b0ca916062f8858087370e6c45383948b5f21942d748e1967e20b45aa85330cb11f6e1e287da8b9f2da45b588e10b9d20763c4881c908728b4414882b1482065c4b241ad9282210c0d6497b96ba259a4bccac3076125de2f786290c35116e241834508b525d636686c292e70d8c1c089369223046c48849718c76212441f496f846201624b6ca5d1279237e3cb88df0f2525ae159880e89ab135452a4969881624da4b3cb7312810c6618c8702858b0b1445d49658b8e139a441c1b90376087a0f1c88303c5258e39f8c2e92c317f441f41d583a621c40ea495f89ce2a0a4aec66502e51d1e3a3879690eb190443a495b89ce175a4acc09903c913e631d883f0bf217ec27482fe821b13e4086495787da255630084ae92a72d245ae49518bae245a4a7cb7312822e622a5c54b1281253601c8172892b294c52a81a5047212524a5c63b107d252600285be928720c46348942928f2eb442d43a3957e0e8a4a2c4e715062a5203dc07b00f1250e6128179986a158c0bc4935881a1e6a07cc0f9107512d639e87370969116e105845a92530c3414545e18bc22502429c29310a60a42492c45f0236102c432839692171cf4392840b04311cce35e88310bcb1ccc2f2473f87ae0f6411545898b1220b237dc72d0df51626359873e8b03164c2c0457b8af616242bc46cf837a1b3a474c6590cb522fe2c8888c902b117c40a48bd8c8201fc4658618840b209c415882d040a134438a88bc8cb3195c32c48678ffa20ac433889c910f016444348b985a6241a451c5f70c2d224e047822a8f7317f44514791867e206a335c66b0d6618fa3b1c0e911251d6e3f7883c8e3f08e438147198b161e243b947078e4a1bea2ecc8290bb212f42c7467d836e185a2c3ca3f0b0e20aa2f0cb55105a2cfc29987628b0f17242c34205840a20b22efc71d0e0e12b21f4c2590c020fa22c3c4e70f720a122a5cb55105a2d245ae867c8a4f1c642a541098242042224ac5df0bc208b21d9c827105a0ecc0b3852686f3043c1bc4313904e190418940a1841a18ac050410d824604342c1849511721e42262c5830b0e131445f84948767209c4168715105613441d98145040b016410245ff821e17fa35dc7fd068d199e169871e840b20b441584d10e2a1584102404791d214b2019c033008d198649a82268b9f1acc11643e984b612bc3ad43db983a308433043bb8cce12ba16bc20d0c2d0a16492890b07b5095e16b89251216095a125c2d71216249435d83e904960a142e783bb179d0e1649483848fa3249448587d08bcb24a42f2465985ae1962352c2d70d49130e16b84c28063242c018456f921624942b743ab85ae249448586bb0755172648585c8875b242c1d64137921604da273c92509cd19fe492867e801724940058a771515096e494825a895f24a4257494185ae2e2249fc92514e924f64928a7292770b5c5c549398c06181402c879e926f046c22f83a0926b13a42c9876a910f20b438a84cd092121a63fe87250b6319d43ba4047808e16c2229c453110e112a197c32f10d20cda499c58b0efe1dca498c08f01c123a61a7828a8f571ff444e400f807202dc0074621807223a210cc11b08be0e5a072c21901de03921c3c5190c410c4e413850f0e2a1c843d542a3924a0b5c48583130cb224ac1c34179925219bc15140a1905204540bc80a103ad24be3d387948bdb17b41d14895912a0a22052c0c9014a08aa084c1090bfd24b6205828891cf046c473492b96a6210c5aa492998f61ffc63e42d796fe20bc16b8b80896312c441649278a36143c3a083308d9f0444367492594d206dc53547ed951a2a643f6492388ba0b4c225435189160b4c1a84921807e0a32482c0eb105a133c43b4449920a1122246c48d104d247e01f82b90401157e01f855e923b092443280230515246e4188c248d1f1a24347822692330924065459f82a6167a0ecc56903b1245e32a83e6922b092448a4045897e0114414491588ba0e7a489c24905250f5628b868f07a9076628f822b010e0762419ca7909ca2a04419491188be075a480c5191201192e11382d90c9521de43b8634820f044c083490f905a107c13f82a4921b242c41389b90faa0eb20f5c51f03d50ee61dc890b931e146c4c849098c662d82483c45d06d20d4444384528eaf0ffc3ab47bf8c861efc2a54905914e113a481c5f30bea089a0fec3f303fa1f321dcc3b9026e1f544dd49018c56186246ac7b50e4a1e623b9c77111aa1dca47fc15302a20b7247ec52f0a5a2134022820d02e123ee314861691f317dc30b48f796d216745b548f587462aac55f47c796d21f1c5b548f386c60a0a478c5950eed23be088839680df0bb403782f484af1aec12b85cf0496) (ReplayFast.packedGroup 6 0x18ac05089e4941720a4315886d0a9d0a36022828c941308f43074a07905e090c40780bf05e5198e41782490cc5281611e82ec8927209c1ab805500cd0f0e1b083c309250976242825c9407021c0e941cf810e073a443c82d0f66221a500c405040127fe417846105a60bb203dc60f00f522ee0da88bb03ad27f6314890312f51f8e1ab87e28aa306140c4804d0aa1232e30c88cb0c29277e4ef879693f721ec0c149f98a36146419a49f78e5a24ba3f2c8290c561f924fac7090fea19d436087508d3f19dc34f82a492270ff448949f387e606e44f8c08703a927be5d986ad10be1af4365825b0776158c61a8c25106221e44f6c4c5178d27ae298852b01160d3c1764965947e20ac4148a2b0bba25924f4c6e50dd220f2412c72510491b3e15c86ce84972e4412549e78f8223620bac60302e908de11b824e919b2f0c42b47f984860a52216c24911990b36386842c858f083431580810b3e1fe20fec1ef03e207f416382cd045501b6043806d03a9157e20280170032157a4f2c4eb0455278e1ff88ee92fb0bb4145808b12f9278603780c293b720ac0a7841f13b51d1610381d6895f16443a243c782360f1a1edcc1d182630841ed8c37095d1836415841f00aa18324efc8e30f2920963da879a82f3249c5d88bc50d4e21e41f58b99175a2f040bc40758e7a1ed43c9406d905e01d4412806c874f2a043f68a9b074d271e41687090d1a19d4248406d80ea01b417742f784920bda43ec827043e183c02880668eaf03d41154385904e02441c241a586c20e043ab41a194a629540d288290bba20ac0d089c6830f024c2a080de81370834315887c812b025404d818682e320a4106811b02e1204619f881093bb06dc2fb81d493b7064c026818493b309fc469495194f22a34272895093af005c00c801b009527561af83570e41274e23b844c879304641e48398872f026404a839a813f027c1cb49cd855202ac15248d18c562342041c1250105272e26186a681df209c10e81b503ce023c23880e101de20ea49cc1b70c2d06e615982b903710ac612882b305611546092822a8583147c16088ba83f7189c2c28550837306e40fd460d843a1832383c6770cea22ba2d4c5a906be0cda18cc88b0e0d0af615e85610631019628f80650455077e3d9893883bb07740ef81d6820f06c408349c98c56105c30b49c7833608aa20dc21d0835271611282028fc7183c19a42038c56143c30c41f783ee1f320ffc0990146061a0dcc20303fe08aa096c1b90259020e0cd87e280cb020c032485d833205223bdc68d10b91de605e851e86331de43bd8318938711dc09881e08fe311dc3f849c18c4e26fe481861684cb101413242718ba225b413889049033109440c49bd8cee1b5a4bdc617118618724bbc62911a3146430b477795560ec22c9c593116a1d343bb48c98e7a1e4a3b8c77511921dc2401c50f12ed1d1e5bb86a4851f1d1c3c9426d84da0a3a36ec82d16aa14cc4bd43a987f6200a12dc25b07511b6e36e88d10db511560da845481f303e44e849b7905a19d438a87d88217041408549b597820d6a35cc80516c1132e5e1835a84c720ac31d84cb04c518d63fa847909410de6307886282a305441bc45b1905a132435c863487cb1fd42d843b5876a0f924d9c5f70c521ca24d8c58b0ed926be01c837e85932cfc4b3894116d22dac16486569153199c45484a0935b09a443149ab826e171a4d4cb77124d25565d2865a927f0b4c401c33f065d128616984a08d87245c2e543ed9826308461b856304b2096c1d4895507da0f2c618449d97662f120d4ca530352295220ec36308be1b0a165c5f7100623ea0dfc621043e06fc20e42c5904e146c45e41fd91760b2c162412f8c1e04bc40b41fb83fa07ec3e64097811e025a20ec21d08390c1640b81e50126127214dc26905360c14429493b87e611fa26ac4d514a51ee616e832c821b043441346858c561ee22bdc73b0be615ea1f0c68507c10c4618883e08d0f1a1434343d186221a1a12dc25b07a10ed612d83b48d4b24ec352493d92762e7a493c93b173902be057893e87632b141d8490594be24f2409c6c11025236e0db86168ec703ac3b148d38a32249a3acc0e912091b26469882c8ca711dc3ac45cd8b9a20aa2e1c8db1059134e34a84d28b03007c00d85c288b70dcc364440f8e5616021eec40f08b50d9620683dc857f047415f427b86ca09ea2acc559104d15be2fc872b0b26194a1a9c05706a50d2602b8348814b01d405243e78ade0f9a39ac82b099e18ec39a49a790ca2652433c7fd10cd0b7e0da82df1321188613a862082ab02040aa49a38b261aea4d0c1bd037e1f5a167c03f059d01ee046807a92c705340a5821e8c43053431044ad8c5e1894256493192c630b2079c82701e624c24cfc68d0f25227644e841685bf0b7c4cf406983c201a40f4499f85ba2194364499d8c0a222a4cdcaab0bd90396072882693330b4c3c142c5858a147a262cba51759081641588270c820812085c827021613124cbc2d30639265622e83f508a5264e38187749323117c327c8650895138e271864e910f20b433a888692530ca4494498f8ad21184035424d905a0fcc115824d0559219e0e18866931b11741fa88728bcb1af42f2465590ca114a10cc8650431139e27385d28adf15bc272865492d321944b4498b85a6)) (q (ReplayFast.packedGroup 6 0x118450280ec821f1c340da84610ad2005c416868d0e621674076c40b101d02b623b8564807702b4314820d0075031624581b50896114447f810f05b900ee417834305a600ea044c2710c5628b2032c73d064500ee4178065011203b401d80c484e309c4315882907722694314820d105e0224324455389a2154a055c8af01560aa250dc72d0b5913de30284f6943320ac51f85dd11e122ae1d3897890eb21d4415406b889e22ac2264017802e007c03543c98792175a0c4c189105520f647689350c8a247a317c6250c5e20f2325c6730c9502c60588260897720a425d87e68b8720b433a87c10b85283e5078bb885b720bc16d86e2825b0df40964a1788961cf41b482ba8d37117c1b184508d271a4c34d892b16c1171e1dc85c692ab13fc2a9c7150aa51ee631087b8926b1ed449a48dd91ba0e8a478ca4912d9239e34b850c90df222c274894886eb1cf41ba8820901f0804407803f131d187e320861e8edb1dbc471876c8fbf18f430d47dd8f761a343cb47c384d61f0a17dca99155d03c607882fb0151047e08f818a895712ac41e87df0fb91fde3da88f08f0b25243c284a312a91fae3d3879a857b0af4413464584ee09ac46f45938fee164a2ffc429083e1e6a0c4c125031e06222afc365055107762b484050abe25ac115410f8bfe043c0ee43878c560e1a0a0c1410c891f863da8318884f11a4437425182561c4209ac3f304a204d212fc42704bd1c1615988e68dff1fac2f4454d8f4a18bc37f87e10a99156e346870e8a93209c2ad87050a91284e320810a8ff701144f546478486214a293c7fb0c8e1ec4293489988522262453c1ef08dd018e4178249114e24740318a1180be0bb2507c9e91775281615982b900d5280e271886493631ed4499496580b21aba463c119118d21663d9899e814f029c015821e873f21642c589e7073d25263da87928f870ff43e14587908e178c4a481a088f30924149891308f1118e20683fd0f3500d601a829080830d3402085aa86030ff420f83f685d720bc231830105d5011e2c380468133028c04c818892ab17d4445490f88ba0a0c12487810741031e34b80c691db1014135891e82e720a4202818f02e5239e1218290914b18a4481861688931ffc3fa844890b31e244d841899056062442c818a8a43277c29086950d2e2702166c4ff0ffa0b32447c88f0d2e277a447c4e90f350a1e39b87b50f3502363d980590f3101f6316800304c100ce143803280f301f404680788daf1c5436b488788ba0d8c4e9487d85a620ba42bc09309fe07923e5c7cb0455213620683fd13bd20463d983e48d5f1cdc15dc7b30f25078e0f181e0851b124435780c705760a323e8c85712aa2f0a3dec7b31059119e41584d10f82119a05ec0bd01920e52395c20d0c3100263de80088e3b09cc45640098e3a0022368c2731021161e022853084f309e436a43c98772161a1cec46b14050a163e88285105107fe1ce888f079102560ff809507290a5e41782d30da1028631480a084cf099c14b45938e56164a2a8c551105512be07584ae8ecb06d43b2481990fa209a359c3750d6501ee00a807a83bf1cdc0ef471781fe2062335c0e9110d026e314809a82e318ac0b84083810620aa132c26b04c90fb6335882c87b70fb41ed469f84ee1a7a0c3c225030d041e1b6810684c309845dc427184e2229233dc33f0da919b62458273127d194600d801703411416010801d034112fe2fb862912f511e620689de858f239c163806a80c3017c03081d4882b1c0c11683778cda2082191c11b06450c36417832b0d2e1a5418681b7093e199a186c68d105e009c414832b061a09dc28d897708aa0f7423a8461036a20b416b856913e6214c121898f0816247a14bc23d052e1b9a04bc8b713ae025c025432388160aaa18dc67b105108261fe803683970d6c5e18b910cb5059e502882e804f009c191832b02ce117c22941678d2e1a5428d8611093e27220acc2090b05009e34a8697004e127c46840b3871a21b2058c23b0c5902763f088ec804f146c50c851b141e259450886f1061a09dc013837306e21c5c3078827093612fc285882e804f009c04e80b30162219204ec73d0a36213446881cb02b214d40a2882706ee02d405b850506fe194420a879a804f06d4191832b121e0cac19181b50de61bdc50988d102ce06d439e868d105a0c8c195831b04ee0d8c1b484490f3611e4214876f0d3e009c432805f0139243e4458231121e11e4224490f86361a3439e896510561bcc37b86d70cee243c346882d04ee0c6c37b86f30dae10a434f802710c9243e3cd8a17121d28663158618882b1ec420a4a17804e0dfa1d2c23b07492856214879a94271cf41b484490f3611e43b4c7690dad0196032882e92cb23440db8965104e18ac403496586460cac05a80b71321161e2c389649423022c04ec323061a0272507c62b10890abe41682ad10b20aba04ec82f049213b2032c461036a20bc04482ed05e2027405e806491f7190424f883e878f17dc47d424188d609041e34a0d8e7e208243ec35710f91c6e24583690e35138e04081b303a10d2620a84e30691179e2f3858e93cb07bc0c781488c93046c235864911cd073e0f881ce8d67122c23b845484c32eec181826086ab12241aa83368cd320b4334863f0d660a4a1d2c8270b0608b427d83a48143) (q (ReplayFast.packedGroup 6 0x18be3a385e908a1189e1d78a1914590d9e10f836702260aaa2f6c1f113e1119e4d484670bd324ac5ae45e5843e18244f145d78d2e226a2e9c0fd01fe18144e445d1881608022dec2250c31168602c8792875f0ebc4b689051102171a028c0511055036606c86648b271ffc23b87748b07122c3f5456980d223e22b2c47108ea1f3229ec4e709ca23d229ac82713721f542e4452f92da1f2409b450d92b61f241db44ed87ce19620dec0550a0502b60de80ac83f707ec41444b787721fb2257c5c712b512ae13b826b105a1c2407144a5922a027c406447392621b14365825b0776158c61a8c25183a0d8c2394497951a139454a8776826f04dc4b68905110226aa1a0c67f06810c4600583b90d021fb418844698e4e12aa018c33d0061119e5bc892688b32de449e445196f21a92220cb77127910c64028692885f20145b144118c661a4a1fbc63316c50e8e55683a2815f02bc54243b9815e2a1a005c0af00150a1614285d2876f0a142eb43b1850a2a0a1d7c3b90ba10e061dc8678826f04dc2e8437d8e4a1e12180c26b06010a8608084ae84a31ed4150417586c61d920a0c0b502e903ee07d814081db004407641b183620942019c0b700650d7628d872a869b03ac33543438a2a207a1a0c68106810c464bc8310868322ac18843298d220ca219ec1370cf10ce6396833a8653133428642fb951a139417d431d8bf217ec43743078c7a200a16ec82f05a605ba160c82d0cd601643d984e90f250a9639b87e8846b222c3cf402d805a08aa0c5c14b0256062a119c82b0c82119a0f0c627114505d616a81548123209c1ab81c880d320bc28d87f50a32143c289851511820a9441680690f66109416988eb07f21e4a034c7b30cea1094413848b0886110421f843508621abc2d6896504ee103411986030c3a08944178999067e08843f581750b2620a4415862100d220ac19f89c30262035c04781bf0dce08f411a83bd031e060a034c8d9026607840348091043e08f4253823485670e0439f8810854b143c41385190a360d5c1348999105d02ae4178665048e02ac06c830705e90a8618784291056060c43d8898850318ec4b0427188b61d5212fc2691331097612380bd05dd08de1ff859f07ed088e2c884da82b7038c0ad41758b2205d43a6878c844320bc12482d313c107ce111835d04bd07961b988148393209c02a838483771e8c2f441ad908e03d425b85be834f10a43b841938032045c1cd80a512b1050608084970e2d038e0a08490807b1b740d68966805b00b401e80e283230b4c4174181802600341fd831c82f3259c4a0892b0cad05be417834d0cc5056629a815881db0054076415d8376220c076c23f12490376417808109d9036617e82f903210316234820b06820972044c51910a102163db852e80f7180c03f406593a2273c42385670f8d013e31286ff0c5d00ee205882f049223bc19f867b07f6278200dc8290f4e0a8200bc82f003618a401d82d3036a083423087b309160cfc00b804f04ee01ec04481b50f66013c241848704ee118439e8433010a16b4206880f03fa075c0ea881702ba0204099828b10ea08f4032408993a611343ff86750e4a1dd43a785ac80f71184191811b0cf6280a00bc01b0076005c13b82d30e2a0c9413481550cea1f64415845b0fad005e205801b0c520cfc16981b5041a11842b480170f661c54407859d140a19d431f84d11056281c05040658c42087a027c8df00ca1e4a01dc629041a0364415803b06d2117c31080c4807700ec4d283b90cf202bc0058089150e1a043f68a8d0c5220cc1d883e109ca29e431580d91086175c2f688050d2620ac03d801b0f6619d460e8ba501da06d4460820d08b620bc5c8856901ba0b4c26184a50ffe194c3ba8133033a01f435381b5105e11842258569002e2e4461e882b043a31a408d864906e2138c045821f156e0534027895103162d240c986650b7a24c400289270b062ec45e2887907d617944188c0d02f20e340b741798e4a1ecc3a7811b081609243ce890f0dc609dc48e85a082df0d3c47e40d9905e006c06c82d3120d03660da882f01b2037639e866681b31c3c2ad80d584ee24fa03dc477036a1a6a028c9fb0301006e044803b134a0ee433c80af150e1fb4546862910660ec4005868107c2043c076862b041a09c4416853316aa122c2438483156e0e8c4028b6116ee1a9400d882d04d22284241848706ae06d423b88b701b201ec416826906ae11dc0da88b701b22284217822108fe035402880dd012e02b420882370392087a03dc0e702de0df4416826906ae11dc0da88b701b2275c02880dd0d9a078403d83af0f9505be23f82b705660b040f283b7075e0a9200dc45f036a24442058c1d187a2e94634801b105a06d415b82b30582244200dc16f003617840bc882d04d206d45c7833f101d05e6463826102f105be0f9840b023620b4134851f007e05bc0d3833d052a092441741c9839214f2110c477105a06d415b82b505661164110809684e320bc416826906ae06d4169833f067202dc05a8494821f2d5441685330d4503b6076882e81b320b406c808f127503b60878629179a0c2c193820d01d9043e0da8bcd0cce1cf408781b506a1043e08781b505a6199c5e6827106520a040aa899084e30b4c1b88373067e0de2087c859105903b608781b50ad2) (ReplayFast.packedGroup 6 0x177c15e42718f76237a10bc7a913bd08565a48b5d007907ee32f83da83eb2a8c0fa8aa0803f008400f88f6820b040c08285ce824f048c09385ce83b72cfc0c7419d919e06820cdc6590dd61f1a09fc87918d21cca09ec6990d3a237a09dc675095503263d98868818309a446940bf905a209c1ab821d04e20a5a048c1791731015e524852e806f00dc4174043951a19aa01dc6750f661dd40ce8346806f18a401b85f50a26001c30d40378076143c413851509d2146c01b80070c5219b4028882d0b0e17cc30e403b8c52001c30c4035808600d201bc0070a32232a017c0bf105d00b610a875a800f00ec41780070bee19e2003c03b0bee1074003803b0bea17cc02c87b30f2613a426688df0e7a277c20685f7036e089402b882f04420b4c22e8923067e092448a8315064a1a942d0809f01920c5c01684a5005e0a22003c007105a00ec2fb85ef0c2606dc31480910e4a00da048c007007620b41348613044a18a441780910a6e0102048c82d105e116c1698269104e18840238001120604e44ef8793081a094409280be808f209c3078091043d00de417833f05a609a401b82950816010436a849500c61482003c03b105a17d4003873d0e4a13a447181390f2e10341348220800f20bc41481bb105a09a42e2862905a60cfc003889710d612cc3d38353008a07ec26f81c708da066c38585a107e5001e124833f00760b4c416882904d2184c31483c10116163c5c8803b156e20a42e28a410a8a28ac4d585ef151a0cf4524852f0bee0b4c09f8a950a5217845cc833f0782022c416853316aa12dc4bc8b3f121226a41248311021e1d1c1348c1d18d2184c0db86290ce6001c29b854303b60a2c0608046800f00046068bb30d5a27b41df82d3067e16841e0845d049220b44148269187a31a42e2882706ae2e945d6852b0906121c09e8c0d105a30f402b840d0d26118c1b2813b0d2a085c1548349179a0ad4003838913dd04f6456896b10da0a2c239822b018220c411d813d0af20d6a2c7c903045e04e44ef86930a16088403180c110ca1484023419b8476066c2f545218a6e02420edcc0d1052307461e840d0d26118c09d852103b62f344f78c2f09b21d9c3a845798c5a2f02295c2d312460dcc1bc40d981b220ba291c5150a26165a06cc33f01b10a56417845d0816092419f86a50b4209a404f83f3094a00fc14a44e192ce1162138c09104e10e1622e865486df146c30b4297904e10a412889cd05520494016425f8e3a1a6c45641ab84e61a6a028c35704bd00ee028803b0eaa1ecc0d5840f052d0d0e13786e68537094c3f1429791be1a2c2f841ab905e14ac028803b0e2e20a420586750ffa1d5431487b3108a145428984e90f261a2c3298661032704744794051807620b431e882706ae09a4314847b12ee2664417403b905e1d54295803b00a222841128725067620a433a84650f661c942d6869b0e9e02fc2c981b5094d02fe19f82490b421a94456883710a5014641785c50a56015c11280bf105220b413488a10c52092419f885312ee064c092805108f60a6c12f41938b420fca05fc03b0e4a20b429587550c5224bc13b81ab067e20ba01dc82f007617143aa852b052e116c3148057006e0c9418a87d712f60e1201bc33f11421a941e085a10492102c110867b10a600dc21e843310ca02fc02e819304550a5e33a82250c5220a414b87b30a46267a14bc72d0c2e26242c783430a2604042be873b0bca15ec2bc85b508ca1a6c350836f09c21704450882f04420a5c19f843d08661a942d184f30dbd00ee417845d049220b42958629114209a419f85a107821a940d58829081600ec33d8853087a10cc43283f300ba064a0d5c8a109ea26243a089f882df227c0d5413f827e05bc4d2404185a60cfc124845d00821fec2d5476d8eda04cc12845a1849211740374531867e09a41bc403b84d200ea295c7550b4214ac417873d0c5214c23b2c82f05a60cfc199826900c514c634d893f12f6209a295c6290a32185a09ec13d0a6214ac04581aa8b4320bc22e862905a6114c03488a28b1f185c4e485130e72161a0c7cb47031d119e59f890908ce14a45a345878f66168209fc95f0b0e0ec209dc13f0276163a3aac629105e25dc33688271186185a3a6c36907fa09cc11040d9905e092422e86a500de0362104c82f04921a94489820900de20da335c95f0cd5139e4af84e68e631d444c94531827a14c22a2c9bb0a8a26e2396c0690c2d1cae21f82208e2f1ecc245837b0be21ce434587928dff053c35746e391d2197a0c7c42f08cd047e0c7811e8b6b04fc2da88288bcb1ecc4204279849209e42f246dd86e623ba298c13b0a611a96417824908ba0bd21e0c82f0492117417643bd877a0f04028469b84ee09a43de879284bb097441745238a46185a1efc73d07be10342d6469387fa10343ca42f788d60bda33fc2d3067e26b2016c067005916e654684e50b7119e624588b88cd72a54294c4e511e90d3e124829485df0bd441182ef01160d3c31485288cc71ecc4e343f7968e0fda32bc45d08a506f602b81bc86030da41804653916a089a151c5c712b6245c5a9882d0cb201941514221905e117419f82208c932d242e544d5876e256c42384d48563108c02a83570561093e10f83fb049d07ae44981ea8c6720a40a7840509d5173e2e785331059))))) (q (q (q (ReplayFast.packedGroup 6 0x172205dc4fb0aaa154a054c4e5151a29e44d285b9122e0f141db84d5024616fa019c17b105e20ac14081e302a2101419f8273018a0cbc1ac83a902a602dc019852f00720cc406d80cd01ae174414580bb03fa0b8c17480a9045610e409441e3904e143c03d8204825304a40f1417b905620b400d80288297304c2cb401b90521eec37d85d30d221a2c02c849f09b615fc41f85b70035051651f81450a0a0a8a0a2cb53105a28fc41586590fb60a8a061c0f5029602c2053c7a70f3500a641780290492102c0f2833f034a24943eb86d48053030c01481b7105e11ac4168a79134a189c5408381015e0e9c0058a3f105620a451585c7167e092434380a7105e00a40db80c306a1029e3dd80a7133e1a3439e87970642194a053c82f105620b40db8829049217746068b9114f22f34169833f156e069420189790a7a0eac0ed84c3014e126441381450e7a10cc1b9837110ca0f7c161860f045e22b450384f9066a08ac1af81ef072e0c120a2c82f105a06dc414824905a60cfc17987bb187a18ac2ee846b17222d4c53c80e70c8e1ffc0bd81cf00b21e3c0a281470bf617642dc841d042a30745d286db17321bac26c85e2814f20bc415882d04920cfc0d282d30f7611ac225865513220dcc1b8851b0c1e029c0118827066e1c2c268864106be0fb41a98412839f20bc124833f034a0b4c235864d051e1334065c1130fad030e417882d10560b1c06183230e7a156c4178249067e069413c40c3905a00a43028603058e1a3c4158829039e0f5424f8481019620b434788290c5620bc1b0880b023a15ac1fe824908d620b419f827310da16cc2ea8293018608e411687bb0b11032e1fe882f049211ac19f8273052620b433883d5084a1f0438480cb0fea16c410983e4858f20bc12480290c061814416882b067e069416383230e7a09e417f42c7805220ac41484f1104e20b40e7882f0cd909e6235833f048209e20e7c6030c0a01a417f876305c105561ff811b08d6083416340f186b203c2065c7f50cea1f041b4839e805320bc235882d1056055428d80290c2e0834315882902360924191840b01960e5439e843b087a1c3c2ed8277005d00a60aa81cf105e11ac4158249064e20a4191840b01da1b7419f860f05b6209c43286b100521482193c51b0c56187c41380b7016a06d424a41cf82aa146c417846b105a20ac193882902360924191840b072a1cf40e7882b105220bc191846b0dea046c2058249072a09041b687c10e7a1c641f287870c1e0c4a0e7c70f04ee0b5c45681cf056514860118170864f055428d862b0c2d0556417882d1056193c19382d3107e19044138155105e092432b882f05a60cfc2018487090620fc0da824908d613d428a851309d2137c2908647058610cc1498a0703fa08ac1cb88088caf20a449282750cf50c9e193882d036a195641788eb08d6194e1698a168c9f122c1b48323105218ac1e185190c2d0f0e1398996864f20bc1e183270c561cb2193c829064610fa190c82f067e0c8419384cc87871d34417882d0d5e23aa0d2c82f05aa0372078c0c507fe16040a88241023611ac0a0859f043e00cc0d2851f011e021c0e7820701e20f0a1edc6c707b5189e1c08626870730b449883831159192e3e681f710b9191e2d682c30999184e1f182570ca20982300c50b0b590be61f981250332060a0d1c82f0b5a1174266419f94a629540d181a1033e0be22ebc87912361aa442d885f18221b1c6108c370bad17c63d388248bd717ac1d74563987a158a15dc68d057507e60fc81f68bdf1d9c3b442cd8d7e0b322dac45d0c9d0bf6427831483f71b1c0fd42f985f20bf441d44cd8f4e10344f0419b8336196a146c4cd0519096660682588af32e641ccc5e3185a30bc1ec856110be2eb42b6887912361b1c2f18545185e096c3c483bb00fa16d2051c0a3073109662bc82e50ac60eec12c825a8bd71f2447845c5981a2eb42b688790b8a246c60886c710b615145dd83b50bd31bac1dd88010f8917961dd825a8baf15142eb45e38ac22eb442f856d0bc500c609b87c90061178e35e8879128504fe353874310be04fa2ebc5d70769177e2c789428baf158c1dd45c5981a15e4172856307760ed412cc2590b831b1c2c783cb183916d642d856318220b922d4cc110af10eae59f841084af0eac5e1825687c72f041f145a190721b122cbc839184d163e41886c48af320c4613456d97662f1a2b0cbb10d55002e00586808a8b31a4365454398d219ba1ddcc69077502fe3d980be852f0a5c413404f8e4a013a113c64b044d14de27486528a5f0034300452b8a2e175a0c5c18b1055100e2d0882e856309a415842a186c21f0a07ec0fd05410d0e28a83ce85a30b441a1428587620a12062c40301890ec61d783b08a43137c12f424f8fae093a1c8c63d0a1e0e4226fc465109a1a4427442cb85961c3a018c03112d9131e3da879a896707dc114434f88160d3a255c6631059129611288ca88e70004481446d8cee1b9a200c2690f050e46263855712a90e3619f864683e7121c23a81f287130b4c32b435b905a18fc46b840086930d244b343538b5215821a4c06507cd0d1e029837e868b1a544e041f783ee0fca0cec5e311ca067219ec34509060cda18bc391071a039a18ac4410bd211620a5c9d10ada273a08fc14b023d0af6392833a852f) (ReplayFast.packedGroup 6 0x1ac2728a79134a189c5408a8d152a23d45a38033122e172c4b38381015e0e9c4bc842f08b220ac41481190d0e10443a38c1d187a117c606882f172209245cc813f179a2e941cc406b80d620aa0bbc00d0915056e22f801b1056056c320850f093220a42058619041a054c417415b82b606d4413800d08be006c415882f049205dc08d840b0646054c48c80290e7a10ec219894904ee247c0bd81d5102e02041cb8181124905de55b8a79134a189c540815b151a2a5427288f50bc22d544148a2b0066245c470801b0a6626941c08a79015e189c1d38ab712f22cfc484844117222e6432e856d1056177454684e501ca26ec41381190d0e10443a38a3f02ee00342454177987a2e940bb418187e609b20bdc51f038a09720bbcc0d134a158432d83bf09960964608825701860f8a0adc7fd1056056c414882f0236117c415832312321cf44a4894b0f6a07320adc63b0c5620fc30c85f9113904fe3dd868d027d051630282fe81cb0394287882b0c82006c27888290816046c134882f067e247c4b5851f107e18640db8144827f232409f41558c561464280888a82a3180c3028058827f0c843ee40e581ca20ac3da8737001a252413b84630e550466057800a81cb0ff400d826b104e0034417846b049212242428357067e0a4c1f8881b13c2021c175831f01ca1f32078cc1d181a076c2bc40bb841a18ac0bb40a98572056a04dc33f034901865d680bb093a175a007c4fb09510036415801b0152003c417800d105213c4413814104f61b4415083fd0425003613d827f06c210644ec846b07fe135c11b8581001a15dc078815509de209a007c0a9105e22e400d80a9105e003c41584f1105209fc1ff811b08d623b433d824906460cfc304839505aa020417b80a50136277403087290301003e415801b015220bc00789d90c561864413814106ae09fc112846b0e6e1ed430b81b70da209241fe833f115a25ac09f836b06da18243078819045e0cc4115819b0fea04643398a0d072904fe1fe846b1016206c15f823910aa16dc10887ff041d003e054882f1052209c00d832306da09ac120833f001e0b541bc400f8482167c191800f0c11048e4238719103a0ddc2df40bb983a2ee418187530b8902a60548151003620bc091882f0036054405d4123904e143c415863b05a6042c09189d51315048e41587b50c76117c0da848f10e6219a085c63b036a09243da8123070e17ec18e888f045e1fa420681e5131902ee169867f016e02d40da85b4815305444178a79134a189c5408381015e0e9c24b800b07c213945468a95015202ec4cd8431167e2d1c217862f104e20ac3da8c3d00361904287810b027e0e2439e88c9126a05ea09fc1b5174a123c60e84e5071218d409f873d038618b209fc533181a2f344c589d5156e136448b813f0b96259c18a40a982a220bc054882b042a006c1c4867f004e01d210ac82908160544415882f01520c8c39e817b1291084e0128366806728fc019882a8177269405d41c184ee1e2c14880450381078e60685610cb6217c46686c718220f6c1728c210cbe0fa45dc8bbb060630c4375880082f709dc4178249036a117c169833f115a1bc437c8a07080625f428f822b041a04644304151905605440bd87370f6a0a943c986950337127c468417b9056054400d8269105e24fc278882682b700fc1a7415182a220ac15287371052006c28c8949126a117c34a849f05ae20bc0a9c1b5118e046c41a83f30492138c136892482a3006c4158287081a09a43b28220828b0834430413b8b722382094c9a50a69048e41482491216146406dc4d31291035e23586f4819b09c43488970818b164c07340bb904e26e43ea83c8815324fc169814104ea0e12035c73509f101962728776806720a451585dd095d00a60f8839c803720ac0328029006620b4415801b036a19d4392882f0f760b4c23081410152160c16185ad105219ec3a7886500d502a6014882d105600cc3dd8981105e050400d82d3127e09d41c24065904e143c320806480d7164c2264065905a20ac3dd83b30c2900ce00d8029105e00cc41588270c82143c416810b017619d438181b5091618d41ba8666806706d42458029006620bc00d866d08c220ac169882d0cea1c242e187c100d6112c3ff873d13ce24cc2c882d90e62056c3f2813b0d921a3c5008231007221fa019c1b5105e006c24588a8803700a4416882b006609c40628029105a20ac01987bb13022f3459f8b53134a0e0453c80af0c4e0e9c540882f172228fc19c8a2d0b8e2adc4bc8909050213945468a9511ea20a413886910d1623ec4dd806505fa2e64066865d0ada21e400586870756130c24f883f0c6e190c13b8a1b0f4a1e842058c3d174a283c06b8ab716a620b4140801b151a02a42728a9511ea08545cc8bad10b623345dc8bbb0606066a06bc65b0ac2197c1f58c130b2e0f6c60e81b508ee0b4c45b802e818b1a4434588fb104d00ce0148033018a035a066ca3f134a171c2728a8d14f2033441540d78e4e20ac41687c10e121b041f289330b8619d43fa87bf105a1f044fa821302b61324344835b093e169c2568728819b02a40a240c5905e1aca019c029105600cc393882d0f8220bc1f289330efa0c4c33640338066122a032cb53167e189c5408a9511ea2d1c5ae882d147e20ac4b382c900ca)) (q (ReplayFast.packedGroup 6 0x9d43004099905e0d4402b85150a2613a44d1858680ff26944dc81290a19007e2728a8d14f20eb41db86c3003d01ee03d814500fd019e006882f04920cfc3a680670f661cdc417846b0f2609dc1ef82d3115a01bc503822b05662222033c7b30e6e20bc19f8249064620a43c9827700cd024e417833f049211ac02f89e101960aaa039c41b10c9019e16981a280c30f34115405f905e092404d40538a1e18f4086404d8c06185a01ac48b06d2114a006c00d000a20b42118053009a20bc06b88290492275c134833f104e080c2788225026200d40c14053905e0034002824906c60cfc4ff81a5010e20b4134824908d6108c0ff87f30456017c0898053049d017e4168135045500ce2fe863d0c29005e24f853f11cd003641680050066005c0068033105e143c22f882d081618ac30c82250c82054c0b0818904d20b4c0174017905e102c08d845f05a60cfc0398403002e053401c895c806700cc4d2838114f202bc51583af074e20a44168533001a30745aa8005181a20bc5c8824900c220bc1248b91006626941c08a79015e28ac1d783a7150220a422f882d0a6600345aa80050a2218ac5d28ab7100e015c1a0897914822a3435185c709ca2a5426188f503b6017c245803280bf30f402f85e117322eb42b68483090e2284185840305e6019c0cf813a80c32f342458483090e2284134833f156e126461e840305e6143c315834112f2290446d88450c32067c35185c7044a010c2dc84c303b6152c5cc8ba501e215845d684350e6e1cac42f856d094e2384231869310f20fcc32d81c11236233403e81fa80bf10fc30885d311160c844ef4033801a143c414882d0c56236c0198269179a017c4d2838114f202bc51583af074e14cc3ea8b55105e2e4449f8351156e21145d289b9187a0d044bc8a8d050a028435184e5076e076c26189170a960182019c00d0a2220a4002882d0c56236c5d2805f134a0e0453c80af14560ebc1d38a810a661f545aa8119105e2e440498a8d092e13940198a9507c2043c61e84c3167e24244d48269067e0b4c491840306e20dcc1bc89b9076e266c2f08ab71732245c5d688e10ada019a049c82f0492144431588db0c7a0b34425822f05a6264419f80dc80bf26941c08a79015e28ac1d783a7150220a400687d5183a2d5459f8685151a125c2728909012620b41348bcd0a662d541c08a79015e0ebc1d38119167e1a1c351874715022a54606882f17221d3449f89a9187a2e944dc8ab7076e017c48b8b9911c20262049c829001a20b413480050d0a2714287862b11b61cdc4178249067e0b4c4ff840301161b0405c83f3094e229c21b8093044213dc0aa8692817311e438586f1008a126a030cc0d0ac2217c60e80608143139447a403d83da1d1200fca7912ce00f400f81a10b71026632e865b03c615b4265891a80c32e64030405f8746178202bc62b108900a653c89bb00510036413882d000a003431080ed08b6011a006c00d000a209c10e84e5105a017c24589bb14f220a451580991052017c1958bcd104e18ac28d88450c320c244168269156e22841ab840300ad02662498ba5105a14cc5aa89a5070202bc55b813706821a8c1d38979150230f460e8c0d105e2e4402884c301122cfc5468909152a26a447a85610bc22e645d6856d00ce0efc4708917076e030c07a89b51262177a039c82f052a092419f81a510c9019e60e8c0d0ac2196c1df84cb123609643638c110a8a0f8c12d8bb90bd22eea02fc82d104e0034033800500be20a4310882706ae072416f4067801a209c002805f105202d405b82de80bf20b4413805f0cfe20ba02fc827001a18ac28d80b5016e20bc16989390b69015e416853316aa26941c08a7902322cfc1e886a3015e0bec4bc89090e8e1394546800d08be26ec4138c1d000a30344178b91049226a402b882d06d2017c2584057987a2e941cc8b990bc223d454a8a81026e015c0188a2b148227444e7811b0816242c3da84c70c6e159c2b8839503761ea4016812280bf10b41f9403386d20c04083882f02ae22c2014c13715022a540fa88f4801b20bc416882704d200cc19f882d104e0d5c1348829001a017c16989f8801b0cfc416882706ae001410e8055001a019c0478029010e02dc070811300e60282006c005105a209c02a873706ae0264134833f00b611ac006821d0456129c05c8005024a20b439b84090c160d9415481830332159205cc791086d02861fd82f6813320b413482b90abe22b202fc1b709e9016e41689cd06ca25aa00bc0bd105d00360348005001a20b408d882700aa117c0768357002e05344b1815d043a15d402f81d0802f117c205882d0bfa046c4138055002e089430d8713017605c40bf803902ba20d402d80a1054e091405c839a802f20b409f845f081617f408d882700aa20bc1248323073610fc22284471316042c00b84f5013214741f9822b04da0974040892480bf017402f80de827f09ac38d40e586ae100205ec0bd048e0bd200bc5990a4a0382006c8290bfa01a427a400581ca1074072845f1056056c3e08177036a01ac006849902fa1344320850f1052173430c811b0816083400b8835118e166c115800506250036415815b02ee209c006882f02361f0422f8249051e09dc019c40b0492050433d8218801b006c2998b3f156e0034072815b02ee) (ReplayFast.packedGroup 6 0x303422e800b090e120c24c856913760184047873b0e72105c3b189c0811f252445f86910d16105c0fa4061905a2d5429980510d72146c05a80b70b7a06d4432808f089a30745d2847100c20f9c4a984e1036e06646168c2f10be0f643c4807d0e8621e40d1885b01ea2eb2005c82f1056024c41480ad017211742ee8a2b0f6a26943138a3f05a62adc5e6893f02c209dc13a89a1105a0b2c4db8385110e11244398675137602d45d2803b065a0d7c5c880e30c5a002a05cc7b50e4a160c06a85a4815b024c41588290932209a049c82f05a6024c0768051016a02dc056882b105e024c0768161130e26ec028851b1196190c314847b0bea17cc09f85bd036a15a405b80b50906121c1348533156e26941c08627096e25e41888a3f151a0b4c19f8bcd0e4a029c05c87a505fe2cfc51687a1141e2d54087814712121d84270817f011e3074124845d10ca214c22682b5056e2e94238813b01f21d0c1f3887911c20fbc0b58144815b219414a408f80a202dc05a81610906121c1ab826905a60cfc12984770d9a1f8c09789d3015a115c04780cf03ee11fa076c82b104e143c45e409390561ed441782d3105a03ac04985150a26146c27481f9022216b417f840d0946164407e811d0492097c086828311e60e6c21e80ec8223024c03480eb105e0b4c49f827502820e12076c865039e1dca049c0eb105620bc076893f04ea024c4168675105620bc07580ed127e09dc4d083c705a61c9446a888708921d3c41040ed905a1ed4169833f03ea06d411787590d22133c44d88df109a232414182490b56045c088828904de0c94076821e81d7209c28781e88027004c05a87b881d303a407587b30cea016414641f98be60b9a0fac6290c2e22942f985f50e720bfa0f4c827105a08cc10241b391921abc1c4416f90ca11f41fa86d281eb23840bd406188ba092407c8407013e245442380f500c203e2042c16f010906be02289ea83370fcc09281f903d1040e4d28381006212dc4bc83f7062210445c88a8d0ec2253c0e8819b0366026c42f810310f20f5c0d1865109da02820cdcb91174a26a40cd885f129e06cc04d8bad100221e418181ae83b30cfc0ec41ed8aca08020f2c74b104100ae22e81e500560fd450889a683cb018c36a899483c71b6437586a481e31c9407841d984d221b20e7c0790e7d029e3da8725014d051e51f89a50b8e189c4158043078a051a0dbcb910365051e51f89a50b8e189c54688dd0086051c06141af90b605160e7814482d705f44a3400f904e155400740918c9202420a2cc0d0345002e59f8c0d134a0e041dc800b096e25e40b589cb10be2d4c4168a8d0b8e010c4a284670ec21d0c43c8145036d068e2d485c1034606bc12d41b7981a06da0cfcc1d033d06de2d485c103460ed40d7c3bb035e06dc1e58c1d0eb90726484876109c22e444a781d1013607220d9c4e1129e074404d81b283af2e444a741d5836a18641ef820d12d6247c4c741079052041c0ea872f138107564148107068a24ba0d6c51f03fa24820d2c61109ea26744fb419f835a06dc0cf83b5034a142461841d1974a06620e4c85f0d7a07220d9c85f10f206ca0e7c97f0d8e068c12d83bb0a1206ba0d9c91b0b1e06cc0d785e48393068c43c83b5123606bc1dd4015803a04943254011802200542d741c58696082c21341c3870217ac31341b7986e158a0d9cc350a8506be61a8562835b304c61041a9969210ba0d2cc3d12ad068e61e8544833f30f42b9419b8e8e15820ccc4510ac10606261856082ff1144354417982f211620bec179173505ee4b38b9a80cf019c41741778a0e23120b8c8490a6d05b628683c880a7014c413411f823e20aa0b5c3e1075505861ab898a82bb1f5c49f415b8492102c4b94157837227cc08a81d682ab145c1e7415380ae148c19d40c789721304063414d8c56143c19488490fbd0336138868b0199051e28281ac828b216c5d68b99069205e209fc6370c4a186209dca5314aa06a40d74137857200fc2e84135974a095a098c829097a179a091c16d02d60762040c21d138a209a033c0810366019a089c0590685043613a867a821703b43eb4107905218c443540f18f4e16b2018c0310c4d03b603c859c81c316343fe80df8efe1ecc392878c81a720ac52080d281bb19dc15740d9934a209c4dc87d5076d01fe520882b104e1f5403f40d3832e12ba065c76d0ee10266092809881870ec454a40bd9722028205dc36f08e6183a05cc725098d028632e87d0813713142b64099822a2792033c1d505e21de4176400d904e1c343904005836a001400680671142121c04c4067801a0014033809b05a620ba04dc45f089e11d404cc82907ba03b4205805f012603644b1894c8127102c417805f04920862006c1b5001900a62878056801b019c20e800c803f1ea42d6400d80ce0014315800d105e0b4c04c809b003e143c194897b0c32089405084b509d21ffc27e81470cea1b5a00fc067001a001404d8483090e2e444d2838114f202bc04c82fb023220bc1a887b3167e1a1c55b89790822130c5468c3d04920b4c19f82f30806209c4dd821d174a028439e890b096a073c0498a2b01a61a342038029179a03e45a3801f01e1028641782d3067e100c23281ab04be024c503822b0866129a04dc82f06a20b4c19f805f08be195424a88730046))) (q (q (ReplayFast.packedGroup 6 0xfcc0f581e702661ffc3b74043843a20b40da84770562025a01fc00b000a0ce401f84eb06361bfc0a882d6806f002c00289a5121a00dc0944041801600144d283af038600de51680a7148100be25380990f02164a016c3eb004b051420e8c1c804714242d0814b02ea067a008c82b0022002c00d882f0a3200142f888290f6a19143928935123e008c0da846112920cfc37883dd090e25ac0d6898f10e205dc02285aa8047002c4158005002220bc2f8882900361ed43228725126a252434a8697038a247c28c8461036a0cfc378896b131e147c103887105ae05dc24f804503da1282008cb91105e0b4c19f800b003609a45e68461036a13944d2838114f202bc17d8a8d0c4e1c8c3bb811907c22cfc208882b0a661ed451f80050e4a029c2638829145a10343d287a10bda171c48f896b03422adc4c7822b0a3e019c2dc88f5041a06a432481db002207444a7809b10f20fbc00a882700a202dc28d813f0c32190c5d28a0f175a216c01182d3001606d400287250fea10fc21a8817116e04cc090876b08da183a011c97500c1005628786410c31004606081610919002e00580110a3218a44224011801618a428c8023105200540088269005a17cc2fa888b13be085c20687a3105e092422e82d3067e22b40ec850b12d60214177840312fa088411586ed0dde0dcc1b88075119208ec41584290f6200dc0aa89030ce600942ab87af09e61fbc3704025904e011c0128094805b25dc00540118016146431480110c2d00ae124840b0055007e4178249003e214a011c00b0c52146433e8015081600b42f985f511160044134882f04921174169833f01521b542d58023008a045c04f82ef051e0e6c43283c10f6a029402e882b094a11ba008c5f5001620b40088709057620ac2e184e8805b25dc00540238816004a00ac00b002a1464083401f88060fca00ac01f0e4a002c42c882d004617cc2fa888b1292237c4ef882b061e1d7c01b8227045e14ac005845b0816005405f8047047e24a2015c8950b55008e4bb800a803f002c28c8107104e0056005837d1056102c39281ab002a17cc2fa888b13be20bc3af8249067e089c14580370a550056314897a802721f40174011806e12aa005c82f00160c1c41380130a2a144c28d84e900a220b4011882f00160c1c41380130a360144416806b006e002c4178307104e004c28d8051105a01ac289851509d21ff43d9867508160cfc1698249002a007c080862108ba1b74000821f10ee004416780d70ee20c8c21e80790e7e046c1ca402390520dec2c3401f8cc2064c0b840158f66144c207805911bd004e00586291089004649f815d08420d7c009400b905e004428788270a36014441685130a2a13a43d981f90046137c33a800b043a117412482d3067e18a400a8011004620bc28788270a360144005850f104e188441685130a2a13a43d981f909be19d4034845d04920b4c19f86290c3a06ac3c9800713f20a4c02c835f0af618fc2dd8125022e007c219843d00e5007e4878593036a113200ac8290376161c15e801f111a15f430e81ab0af6001c4fc829310da0d7c2d986690c7e050c0e386b70b7608b4016809f03c610cc21e85a2802320bc22e82490046120c243800b05a60cfc008882909ea232c2fa8225000e00ac020882d04d2005402880b5016e219426682210806010c30387d2808720b402a835704d218a427480bb06ca131c09582a900ee060c05183f2808313d42fa85f30226018a015c8270faa26940088a2b151a26e40618829156e14a41c083af096e25e4011802b0652018a015cb550d7213d42fa85f3058214cc45e8a41105e078416986290cfa221c60e8483090e002c5e68b3f002a1d8460684e1020500561348629105219f40f0824905a60cfc2c287a71166282c0228393071e0c5c382870b08e20ae400a840304550046011800b105e0b4c19f845b008609a404987e30c5200ac1698011049209a419f840b05260a6415b837104ce16ac020805506ae0874054845d0906121c33e808f089a03cc2388565049a02ac0fb80f7045204940af818c8127008c413800b008620bc2418487011f0cfc13485ab0492102c1498629008215744b588bd05a6232c33e8225080600bc0cd8665031211c42b2815f0965010e41780230016023c41687b308b6102c22e824905a60cfc3148617119619f402180630be617d4003873d0e4a1a4443b809f113616ac49683250215023e4168827069a018e31480430e722292021c7b30c2e26143c9402b8bee01a430b4023951a20bc55b89a50702010c0b0882713721f5401884b7062225e40158c0d004620bc021833f05a60ccc0b08827097e0e24205826900c5008e51580c30a5210c441780c1105207841c48363183a1cf422e8249067e0b4c199889104d214cc5e68629167e008c124833f00de0e0a011c1c916aa1ecc414829f0e160a4c0228023081a153c1c287990afa25ba015c82f008605844138269097e023c417804302c2209c19f82d300160ccc22d84bf0055023e41488b3067e092405983888057102c124833f0055018660e8144808720bc169882d0f66010c49f8277134211744398792808720b44178827069a1ecc0d9868b13f9002e546882f05a62adc5e68629134a0e044158a3f0c4e12dc1888979012620a451585dd0b8e010c21880ad0172) (ReplayFast.packedGroup 6 0xac416882f001611840da88290022008c10e80050e4a0f741ab8269006e049408a84a704a200f4017856501b900de015882d04d2008c1ab801110521884417800b02820cfc02a81b508c217b410e80050e4a0fcc154842910a60e3411e86650456087c41e818a8057002400580050e4a0aea011c00b09ca26941c08a79015e0bec54689b9104e1f5401887230eee00240028b3f006e05b44cd83f7004614cc024877b16aa1d842708ba5005600b44708ab7122d00ae0118533001629e454689a51372209c3ea80310e461394004803702da266c0028b3f00921dec5aa8761070202bc17d877707ee138401f811907c210440e883eb008200940118009001600144138a79134a2a344dc87d5006e05b402080490ef61394299804f145617c45208ab7174a26944dc88270faa00c4391899b167e2d543b0891711c205ec5d6802a809f20bc008800b008a0012024c8290082002c0028023105e0044022c3dd04d20cfc23081b50bda092408d8853007a0fcc2b280990716039a020c8270a4e0024417800b0a220014392854d0d820cfc02087a713be18ac35a86950376204c24f809d070e18e423486fd0a5a0b4c04583c08083002c41788290022002441380230e1a1b0419f87f507ba09a41698461036a092436a801f00be116c08d8853024a07bc0b7803d0aca215c4de403f83ae026a016c17b01362eb40e5402b974a209c3ea89b9134a2e4432d81350a0a184a011c00b001220b43d989810009002600580050e4a004400481b500460cec416826900aa0d5c3d3882f142a0aa415b82b500a202dc169833d03e600ac0a0821d014e118443280e70aca00b4417800b08c2001439280110012008c01581b502820cec4168051016e219407387ff049209a402a83570f4e285415489cd043a24bc34f851b0c56186402182d3067e034429d85470a82229c4f581e3110a0162016c0ef05f100ae10e82d3036a1e9c19c882d04d201541ab81f302c20cf421a85ff03ce066c1544023974a008c00584e5134a0e0453c80af05f62a3402087230eee04641f08009000a029c03f899b08622f3459f83f70056002c00480050e4a0cea015c82d16aa14cc55b8761122e13840cc88e102f6026c43c80bd0059008e55b800b14f22a34020872309ca002400280a700fe266c4d28381015e0bec3bb8b3f07ee209c01f882d0a662d543b084e102320f84218801101021c945d281990a1e1fac497862b04d21fd40158a2b0faa26e4520882f05a611840da833f179a245c470817b013621e405e83eb00460024417800b08c206d400287a7067e021c0f881d3023a09241c98a0a8047012412580230492120c24384350c2e18640cd87cf0e16070402289eb0a720562024c269067e06740d08555048606bc382403f8012002c07880048057002c0048005014e209c4178461036a1e9c00887250bda18ac15e850f0356285430c8225105a0cfc01d80190042048c015403b87e60e34332822b0aa2058c48f4009801620a4004801107ba20bc23081b50c42050419f803f1052002401d800b002220bc33a87b308c206d43108141000a1c94205811b10ca243c062403f905a07cc134840b10ca017201dc00b105e118441481b50bda0044004821d00c20044005882900d2139453c8a8d134a28b41d7872300122adc47a882f08c206d42f682d3043a0e0405782fb0eee04641f08b3f08220cfc5e680050e4a1ecc5c8818f174a1fd433a8181005e23dc01d800b000a1c9453c89a501a601ec161840b1376281c3ab83b68077245c048809b175a21e401f800b000a1c94008821d0f6619d40178621105e0504130807d0092037c01d81330b1604b436683bd05a206fa01fc85b009e0fac01f8b530dc501864168161009e10d4253404f85a60cfc072826902c20fcc21f885303622822017c1b5005d00260058a79151a269451683af0e46139406c899b167e0e0405782fb0eee2e440c783f702320f842088bcd001220b45aa8533156e1d8448b81d1129e238404d80a110f20fac0128ba500c1002600581b5105220bc23085ed14f22a344d28a2d075e1c8c27280d913362cfc1c080af05f61ddc5c8818f07ee209c28787d5137204641f08411067e2f3400287250f66018c00581b5105220bc23085ed05a629e454689a5145a0ebc39184e501b2266c59f8381015e0bec3bb8b91031e0fdc00888270a1e1f544dc811907c210440cb833f179a00143928ab700f6245c52089830c92024405081d1013621e41f58ba50cb600fc32f8bb917761bac37486e50f8e092c5a982690e2a0024287800b000a1abc20580e9009e1a2c24f861680c7149c33a8715156e245c324809103a2026c43c83eb004a02844c184c709a20b0c32080630f4a156414b86590b262d4c0ea80e6807f002c0da882f08c217b400880050e4a008c124840b023610fc1d0803f0565018e413871516d6041409388f7027a0e92030c82f001620a413483dd08c206d419f8061090e10fc205805c80c32f344178b3f001613944d2838114f202bc17d8a8d145a0ebc391877701b2266c1fb87611052004455b891702f214cc32c817d013621e413482d3036a209c3ea89b9032e0cfc00283330046092c5208641026e102c1ae806080bb25ac02e406192d6263a02ec5ed0492102c08d86cf05260e8401e822b07a61f3202cc2b9043a)) (q (ReplayFast.packedGroup 6 0x3c417400d800e0f740048405047201a4139882f001a23b419f82d302820774431896b040e02dc115837f08aa159442985d1047a057c08480148023001c0028009105213c411185d3104e1f84336882e8017002c169882e8017002422f8034800300241398007000a20bc19f82d308c2004c0108727001619b40008009105e19b400380050e4e1184169833f04e620443bd8781105218cc2028621140e00bc04c822a800320b41ab886300aa12c405b80b506fe0c341328829043a18ac27a87a70d06005c3068047000208f424f806f004612ea005c021105e0b4c19f800904e6002c416801d001209cc417833f05a600840058827105a20bc009800708c20b4c19f800904e606d400b88290c6610142f68067140e0044115401d866e0d5413e882d105e0b4c19f800904e600740038827105a002420f882f08c202042788025029e0714132801f032a05a4013402589e218ac4168007105e1184002800907fa0924489820910da0a74012401d9052101400e8264804f059445d402581061f9a00bc007000a15343608527105e0b4c19f84f50c22174c480862306321eb412482f313d210ac26e80168017001c0028727105e004c230800910221e040da800b105218cc20285ed0132281c115402381060fca010c82f05a6241c004401f800e20bc230800913b606140338346803b001c4178461036a17b40e280090c66019c1bf8011007227cc3fc822a8027002428d85190785001e41780070a360074004848b0785001e4178009003a004c33680eb002620b4004801d04e60b4c245833f00e219b441386750f66007c24889070bee001a00fc629002620b41a6868b137d0076417801d0916002200ec9b30012064448340078c52001c30d4013905e007c004801d05a6004a00fc82f1056002424589d906d20c041c485f70e01007641780090a3218a447c81b506a1003e00489d90cda262c1af800e801b209c320800c8033209c2878a12802b0b4c298401387f219b41624011801220a40a78265135e05ca005c7a703be13d2004c00b000a002439281aa8013004c0088009001614642ba845f036a231a009c00b002200240028725002620bc169801501ca0d5c49f851b016e02d419e848700ae20a408a801900aa008c00e82490816219449b890f07a6007c10d87cd055a0aa433b81a6803f20bc1698013002a039400f80090a36015c41480110032015408f860f047a002c01187fd022a02d405b80050e4a102c432890f04aa032a00ec013105e002c00a893f0022002416980e50a36015c4148019004600740108665022a121c1ab833d067e001439286bb019204cc3c0814903720924429401f8016004c417800905a60054072851b127e015c41480190046121c1ab833d08c2001439280cd036a1eac2ba867702ae0aba00cc0090ffa004c41782d3002a039428d893f00ae20a42438357067a002c23080050e4a20ac03587b50b2a18ec0da8949129606f42ba81cd02ae11fa00ac013105e209c00a8009005220a400c800b008a001200cc50f00660022009c0110012002c0028725105a006c3d98013105e24fc2c188290c42006406487810492017c4b44019803a00640ad4013905a209c01380110476002441680530b9e2d4c0058b3f134a0e0453c8119015e209c3ea89b900620e9c34386a30a1e2f342828019145a24341428ab70026019435c876109c207440198ba507222e440588024802300240088089003e00b4015800b105e20a42308621067e0b4c01783f3071a08ac205891e805f021c0368167110500b60058011000a1c9442c882c8057002441580110a32002c002872501b5004e27385288023007c004800b000a0044417833f05a6054c02b882d06ae27e2008c02b105e002c414801100260114002402385a60cfc096829a8023004c00f882f127e20a4004806b0022090c0114013801620a40028725002620b2011c009105618ec3a487b50b2a140c3fe800b000a1c943c9894b027207344b8804b0ce6008a015c009005618ac2fe861700d100ae00f882f067e002c00482d3065e0a04415846110520f742438443087e00ac02889f3067e214c11e860f02561c42015c00b000a20b4392882900271194009402583b61d0c43c83eb129e2eb442d8024804f002c00287a700121c942b7814d01fe023200fc009104e00a400f4011890e002c1ee833f08c206d4008401f905220bc013882d05a60cfc00f40158012209c31e84ff0a1e152429387fd00160014392882b0f6a098c00a8971095a19cc3fb4027905e002c413800909fe1ff400280e10cea1c541c882d3067e1b6427986a480471c7c3fb401193e6214a004c00b000a002401585f1148226940178a2b0b8e0e0453c80af05f604642728a8d03861c8c3bb83e10f4e0044011821d0e4a06d401b853300aa14643bd862b167e2d540878a1512122e9401380190a0a04940f7895b03061fc44cd8131183a1d8405884e103a200fc55b81a50b7223840bd802d175a0fac0a283e31722196a013c02b001224040058011004600dc002877b0f4e277c13b8725142a1fac02a81b5105e0cfc02183570de6009c37b870700b60aa40c385ef00b100de0058005001200ac3bd882c805f002c0028009005617c43d38011004608744178725036a11842f6877b105a277c3f58277142a0944092803a8057) (q (ReplayFast.packedGroup 2 0x20ba000c17500120004415800d0032000c336882e800720bc169800d001601a4000882b018e001c00280090fca101400c80030e4e1ed40da87f5003609cc19f814112d6218c4c780b7041a0b5c1bf804d0c0a127c18682350ce6079407d400d800e00140058727000220ac0da87f51362006c20a8011001a) (ReplayFast.packedGroup 0 0x416e800880030b74245800105a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880009010000800040020000000000800200840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880009010000800040020000000000800200840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880009010000800040020000000000800200840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 101, 115, 157, 170, 187, 204, 212, 215, 231, 235, 250] 0x4000880009010000800040020000000000800200840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
