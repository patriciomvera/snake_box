import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13f677282)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ae354698c3)) (.fork (leaf 0x19a2744688b) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1558fa)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b435865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x101147) (leaf 0x1d6394718c3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15d6b3294)) (leaf 0x1822e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da344668c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1458da)) (leaf 0x1722d452835)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea35462895)) (.fork (leaf 0x1a224447889) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x16bed029c)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce19c23827) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba3546689d)) (.fork (leaf 0x17627c4d893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac6786f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 40 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x145683286)) (leaf 0x1e62d459893)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10e1f5))) (.fork (.fork (leaf 0x1661cc1b833) (leaf 0x1e635c69853)) (.fork (leaf 0x19e27c4788b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2b9)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239452865)) (.fork (leaf 0x17e27c4781f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xee1a433827) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422644a889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15369f28e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619431823) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c698c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x176ee65ca)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2844e895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c2344678cd)) (.fork (leaf 0x110a1f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 42 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 57, 89] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 46 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14267d284)) (leaf 0x10e1b1)) (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e635469893)) (.fork (leaf 0x19a2b44680d) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x15787e)) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b43284d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x160eba296)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da374668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1468dc)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x10218428821) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12e25449883) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e821) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x150870)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a432829) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422744d81d) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x20220430841) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e2c45782f) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 41 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148689288)) (leaf 0x1e62ec59893)) (.fork (leaf 0x10c15d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3646a895)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x14d86a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xce18c23827) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622b45288d) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x157ea8290)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619c31823) (leaf 0x5b036))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21d439855) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1538f6)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x103145) (leaf 0x2023846e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e2344668c9)) (.fork (leaf 0x13623445883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 43 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 47 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14167b284)) (leaf 0x1e22c456891)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b6354698c3)) (.fork (leaf 0x19a2b44888d) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x15687c)) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15e6b5568)) (leaf 0x1101b9)) (.fork (leaf 0x1ca19422825) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4b893) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d432855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14ce92522)) (leaf 0x1ea2d452895)) (.fork (leaf 0x1021842e851) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x16228448889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e891) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x14f8ee)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121892))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1de39c5786f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 41 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 49 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x146685286)) (leaf 0x1762dc59833)) (.fork (leaf 0xba1542681d) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x15e27c4780f) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x63e)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea39462865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1656c3298)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021e43b839) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22c454889) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1488e0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x7))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744a893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1528f4)) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61b43582b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10d1df)) (.fork (leaf 0x17a2844e81d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c2344678c9)) (.fork (leaf 0x15226444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1e638c698b3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 42 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(finish h)⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 51 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x143856)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4888f) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x18ff1862e)) (leaf 0x1aa33462845)) (.fork (leaf 0xda1942682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ca38c52865)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x161ebc576)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b23544c859)) (.fork (leaf 0x13225c4a889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15229c52889) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x150e9a28c)) (leaf 0x17e2dc53897)) (.fork (leaf 0xce19431843) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be3646b897)) (.fork (leaf 0x13625c49883) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec39853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1d239c72869)) (.fork (leaf 0x16629c51883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x173ee02a0)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21e434865) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x14624c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023c4688b1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 50 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x14968b288)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235462855)) (.fork (leaf 0x11318f) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1822844f89d) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1696cb29a)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1bc33847) (leaf 0xda19416825))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x120810))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x15a6ad292)) (leaf 0x1722dc54839)) (.fork (leaf 0xea19431845) (leaf 0x79072))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3346588d)) (.fork (leaf 0xfa1d439835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d638c6586b)) (.fork (leaf 0x10f1a5) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1548f8)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e234466891)) (.fork (leaf 0x13a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1428d4)) (leaf 0x1822c456891)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ae35469893)) (.fork (leaf 0x15a2744888d) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1857032aa)) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b435865) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x107147) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be2844f897) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15deb4566)) (leaf 0x1f22e45a899)) (.fork (leaf 0xea1b432845) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346284d)) (.fork (leaf 0xf21d432835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14c69128a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16224446889) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c428831) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844e899) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x16ced229c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021fc3785f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2c4578a7) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x145e84286)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e636c69893)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2bd)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da39452865)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x164ec2298)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219c23827) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x10213d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021e43b869) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1546a128e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431843) (leaf 0x5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ae34c63897)) (.fork (leaf 0x16a2644a893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a804))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1776e75cc)) (leaf 0x1101bf)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2844e88d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c66891)) (.fork (leaf 0x15224444809) (leaf 0x123816))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 42 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 56 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x142e7e284)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21742d81d) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b635c698c3)) (.fork (leaf 0x15e2444788b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x18bf102ae)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13e26c4781f) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1616bb574)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1b235464859)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x102151) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1101a7) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x14fe9828c)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619c32863) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16625449883) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61cc31833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629451883) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x172ede2a0)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a432849) (leaf 0x20230440841))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17a2744d895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x14622c41803) (leaf 0x122814))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622bc4782f) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 41 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 50 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x148e8a288)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10d18f) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232463889)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d239c71867)) (.fork (leaf 0x14227c4e899) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x168eca29a)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33827) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1622b44682d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1498e2)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac31823) (leaf 0x6704e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ca2b452825) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x17e6f52a6)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec35863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c234466891)) (.fork (leaf 0x19626c45883) (leaf 0x124818))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(inc h 52 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x141e7c284)) (leaf 0x1e22c456831)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b635469893)) (.fork (leaf 0x15a2744680d) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1887092ac)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1be2844f81f) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15eeb656a)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14d693524)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1021842c851) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a22c448889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227448821) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x16fed829e)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1d21a433865) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422744d88d) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be33c4784f)) (.fork (leaf 0x2022043c871) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x114a27)) (.fork (leaf 0x17e2c45788f) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 41 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x144858)) (leaf 0x1e62dc59893)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ca31452865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x165ec4298)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee19c31847) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021e42c839) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x156ea6290)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619c31823) (leaf 0x4f01e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17aeee2a4)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x116a2b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c234467891)) (.fork (leaf 0x1922a444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 51 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x144e82286)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e635c698c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2b5)) (leaf 0x1151c5)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1626bd578)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1722644b889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1478de)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x2023f470881))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1b235c63897)) (.fork (leaf 0x1a626c49883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1e23a473869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1518f2)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d21a432829) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x18628c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 42 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(start h 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 50 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x149e8c288)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3646a855)) (.fork (leaf 0x14224447889) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4e821) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14e86c)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x10613f) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0x102a03) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15b6af292)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca19431845) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1b235c6a899)) (.fork (leaf 0x10e195) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x181efc2a8)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ac2582b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1a233448851)) (.fork (leaf 0x19a2444688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x142854)) (leaf 0x1622b454831)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x184f022aa)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43582d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x104147) (leaf 0x1d6394718a3)) (.fork (leaf 0x17e2844f897) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15deb4294)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219422825) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d432855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14be9028a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1be17c2781f) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3544a855)) (.fork (leaf 0x14224446889) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d236464889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x16c6d129c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba3546685d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021fc3b86f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 60 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 44 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x145683504)) (leaf 0x1762dc598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0x10f1f5))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e636c698c3)) (.fork (leaf 0x13e23c4580f) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2bb)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1be27c4781f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1646c1298)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1722644a889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1da394668ad)) (.fork (leaf 0x1722a452889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x153ea028e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x20238460881))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1be35c69897)) (.fork (leaf 0x13a2644a893) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1776e72a2)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf61b43582b) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2844e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e2344678cd)) (.fork (leaf 0x13224444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 42 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 56 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14267d4f8)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc21742d84d) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e635469853)) (.fork (leaf 0x13e2444788b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1578fe)) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21b43282d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1616bb296)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15222414809))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3346284d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1da3ac728ad)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f69728c)) (leaf 0x1722dc59837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b235c698c7)) (.fork (leaf 0x13625449883) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1508f0)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21c434865) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x12622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1de2c45788f) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 41 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x148689510)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3646a855)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1686c9590)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2c45688d) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x149862)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac31843) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744c895) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da334658c5)) (.fork (leaf 0xf21d439835) (leaf 0x11b806))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2b452825) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x17def42a6)) (leaf 0x1a631461883)) (.fork (leaf 0xf61ac3182b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x202384688a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233464851)) (.fork (leaf 0x13623c45883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 43 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 52 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14167b4f4)) (leaf 0x1622b448831)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1568fc)) (leaf 0x19a31461845)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d639c718c3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15eeb6294)) (leaf 0x1161b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1d432835) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d69328a)) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842e821) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1a228448889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d633c668cb)) (.fork (leaf 0xf61d439833) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e891) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16f6d729e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422744d895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x2022043e871) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622bc5382f) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 41 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 49 7 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x146685508)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x10f1d3)) (.fork (leaf 0x19e27c4780f) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea39452865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1656c3584)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22e44c889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6584f)) (.fork (leaf 0x1021e434839) (leaf 0x11f88e))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d22e454889) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1566a5290)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31843) (leaf 0x87))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744a893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e1e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a6ed2a4)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61bc35863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1151df)) (.fork (leaf 0x17a2744a88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e2344678c9)) (.fork (leaf 0x19226444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1e638c59873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 51 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x144681286)) (leaf 0x1762d459893)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1661cc1a833) (leaf 0x1b635c69853)) (.fork (leaf 0x19e27c4888f) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2b3)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1626bd296)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1a433827) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1622a453889) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14785e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xce19431823) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16625c49883) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61ec39833) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c62cc51883) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x151872)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x18624c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 42 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 57, 89] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(start h 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14968b514)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3646a895)) (.fork (leaf 0x12223c46889) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844f89d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1696cb594)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xee19c23827) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc3585b) (leaf 0x120890))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15aeae292)) (leaf 0x1f22e45b899)) (.fork (leaf 0xca18c22825) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc32855) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1816fb2a8)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ce394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e234466851)) (.fork (leaf 0x15a2444688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 43 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x140e7a284)) (leaf 0x1822c456831)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ae35469853)) (.fork (leaf 0x19a2744888d) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x185703604)) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10c147) (leaf 0x1e6394718a3)) (.fork (leaf 0x17e2844f88f) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15e6b5294)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xda19422825) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xf21d42a835) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2bc538a3) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14ce9228a)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x10615f) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744c821) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x14f86e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433865) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x121812))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c6786f)) (.fork (leaf 0x1622bc5388f) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 41 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 49 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 44 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x145e84506)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfa1742a84d) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e634c61853)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2bf)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x164ec2582)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1a433847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de344678cb)) (.fork (leaf 0x1021e43b859) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3345686d)) (.fork (leaf 0x1722c454889) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x148860)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe619431823) (leaf 0x85))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c69897)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x152874)) (leaf 0x1141bf)) (.fork (leaf 0x1d61b43584b) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c66851)) (.fork (leaf 0x19224444809) (leaf 0x123896))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 42 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [97, 121, 41] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(start h 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 57 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x142e7e4fa)) (leaf 0x16e2d459893)) (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x18c7112ae)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x161ebc296)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23646a899)) (.fork (leaf 0x10d197) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc39837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1131a7) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x15069928c)) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c32863) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a625449883) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c629451883) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1736df2a0)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf21a432829) (leaf 0xda19426845))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x18622c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1de2c45782f) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 41 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 50 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x148e8a512)) (leaf 0x16a2cc52835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235462895)) (.fork (leaf 0x11018f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14227c4e891) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x168eca592)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1762744d893) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac738af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x159eac292)) (leaf 0x1822e45b839)) (.fork (leaf 0xd219431845) (leaf 0x6a054))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1d439855) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x154878)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d639c728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c234466851)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124898))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 43 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x141e7c4f6)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x188f0a2ac)) (leaf 0x1ca31461845)) (.fork (leaf 0xda1ac2682d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d639c71863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14b866)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a23344684d)) (.fork (leaf 0xea1942a835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14685c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x340580a012223846010) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61d439853) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1706d929e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a432849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ba2844e89b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de33c4784f)) (.fork (leaf 0x20220438861) (leaf 0xce595242))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1de2fc588af) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 41 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1448d8)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x10215d) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c63847)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x165ec4586)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1576a7290)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x5702e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa25449815) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d439865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x153876)) (leaf 0x202304588a1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x102145) (leaf 0x2023846f8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c2344668c9)) (.fork (leaf 0x11e23445883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 51 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 47 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x144e82502)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xba16c2681d) (leaf 0x3e83f07c0f51c83505a074))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e635c69893)) (.fork (leaf 0x15e27c4788b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2b7)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3a472865)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14c868)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xee1a433847) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1b22644b889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x152e9e28e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3646b897)) (.fork (leaf 0x1a62cc49883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x176ee62a2)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b43582b) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1a233c668c9)) (.fork (leaf 0x10ea1b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(prev h 42 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x149e8c516)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b23544a855)) (.fork (leaf 0x16224447889) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x10616f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1de39c63867)) (.fork (leaf 0x1822844f891) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14e8ec)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d81b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x104a07) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14a8e4)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xea1b434865) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2644b893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ea1d439865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x15587a)) (leaf 0x1c632c61883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 43 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xee473f447d877239f2237c3b91cf50ef61de8e6488d70ef47314453877a3982228c3bd1cbd113e1de8e5c889b002c72a444b87a237fa224c3d11bf910ae1e88dfa884f0f446fc4413877637721e4c3c91b9910061e48dca87970f2c6df43d7879636f21dbcdaf07ae0edc6d043ff87ae36721fecc6b0c650fee635863085ff31a417f40c398d2030a060cc69018102c663280b080ab319402a43f798660fd64968b4287e71b14450409381260cc21f7c3550cda283433043eb826e31b21f2cf89125e3e2a1f0cf6b00023db21efc9f513f232120cdcc69032e066a1eecc6d18ea01841b58059026d0f6e5da806d18e90f4e58a8b1706710f363df8d050f790f166ea8dd70cf10ef672c83591cb50ee673b8e79032f065c3c88c70876b399c65d8e6887673a141c68e86875f1afc63941219c8a390c6598e18823738b408d8e2e8017002c71f8e2d1c5e0eac00583cf07a238fc0908def1bfe384400583d1077638fc0908e411c4a389c70c8e0d1bfa0f6c6f643ab9c0632c470241219c5e38b46f28ca71bcd002e1ee812107a238041e78df3079a378c1e48dd307660ebc1da83b9077a0eac0059127224a358a005c00b1ae10eae1d58d7e877b0ef46c443b98772365a1dac3b51b4d0ebe1d78db687670f146e2412187a20f3c1dd83c90796385470b8e031c0a37fc6f78df11bca379c6ef8dcd1b7e04841db83b31b3e36846cd8d8f02da3632090cdaf1b5236ac09083d287bb0f441e783bb1c5238ac70c83d91c2237fc6f883db9bba37546508dd687b338647018cad1c090f5e1eb8d8b068e36321ebc3b31b1d0f4e3878c6c87a337d41c58df6879f0eec1e68de087770f3c1e883bb076e0ecc6d88db31b56367c6d08d9b1b1e05a46c643d1879637021e7c3c91b9d0f361e683cb078a370a1e6c3c91ba10f2e6dc80031b750f266e383551b910f161d783bb1b690ebe1da83af1b490ed61dc83b51b290ee61de83b91b0d0ef61de83c5224a448c6b043c5801635ba1dec3ab1af90eee1d783b71b450ebe1da83af1b250ed61dc83b51b090ee61dc83bb224644846af43bb801635b21dcc3ab1af50ede1d783b31b210ebe1da83af1b050ed61da83b72242447c6ae43b7801635aa1dac3ab1af10ece1d78d8107660ed488e911b1ab10ed60058d6687670eac6ba43af875e0ecc88f911d1ab50ece0058d68875f35dc1d5cc691ae5002e6328d6480130024681800a87470024680800a873f002467f800a8723002467e800a871f0024677800a800f002466a800a800b001464a8006871b0014649800687170014648800680070014647800680030004646800286b30004645800286ab00046448002868f00046438002868331ac6338c80867f31a46328c7e8673319c6358c7c866331946348c7a864b3164005432398ae002a18fcbd900150c6e5eb800a86332f54005431797a2002a18acbcf00150c4e579800a86232bbc005430f9282001a186c93f000d0c2e49e8006861324ec00343079272001a17ac935000d0bae499800685c724c400342dd9202000a16cc8ff00050b5647e800285a723e400142d191ee000a167c8f500050b364798002859323c400142c791de002a162c8ed00150b0e475800a85831ea400342b38f4e001a154c7a5000d0a963d1800685471e8400342818f3e001a134c79d000d09963cd800684bb1e6400342578eb6000a126c759000509063ab800284771d5400142398ea6000a115c6ab000d08a63548006844f1a9c00342258d4a001a111c6a3000d086e3508006840b1a7c00342018d3a001a0ecc69b000d075e34c800683a7197c00141cf8cba000a0e6c65b000506c632c8002835f195c00141ad8caa000a0d5c651000506a63268006834f192c00341a58c92001a0d1c647000d06863228006833b190400341998c7e001a0c3c63d000d061631d800682e317d4001416f8be6000a0b6c5f1000505a62f7800282cf001c2f6800482cb001c2f5800482c7001c2f4800482c3001c2f3800482bf001c2f2800482b3001c2f1800482af000c2ee8000829b000c2ed80008297000c2ec8000825f000c2eb8000824b000c2ea80008247000c2e98000823f00242e8800a823b00242e7800a822f00242e5800a8213171c00441058b8a0022080c5ab001103ee226800881f3112c00440f78892002207ac31b000903ce18c800481e30c5c00240dd862a001206dc31300090366188800481af0c2c00240d586120012069c2d5000103461698000819f0b3400040cd858e0022065c1b1000902de0d78004816b06b400240af83560012056c1a7000902760d28004812f068c002409583420012049c169000102460b28000811f0374002408d81b20012045c0d70009021e06a8004810b034c0024083819e0012040c0cd000901fe065800480fb025c000407b812a000203cc093000101de048800080eb023c000407181160002034c08700090166042800480a3020c002403b8102001201cc07f000900de03e8004806b01ec002403380ee0012018c03b000100be0198000805b00c4000402b805e0002014c02d0001009e002802b000d00960028029000d008e0028027000d00860028025000d007e0028023000d00660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1aec34a852d05fe0bf40f6819704b631c446f8c370a9229a450e864c8c9331c4324882b0a911b3634883f718e622bc35988d7113119ee619867a8d7f0b0415487b68d7731d429683688d5b2b2455984048d57161c3228ac908091aa6094803f008a16b6560864518e5118e3148a68825301040218045000631b405f85ad08c604a4353869d177e171a094c5ad18da04a405f8039005a00a40f881eb1982178c13182530d5207c40f58cc1032e31e434a853118ea16ec2ea46a997721a7234ccac118e62e6445785ab0f760a8c34c8bbf0bb11a9e63c85bb158231cc5cc88af0f721eec15186a715be19c42f3869e8d4f10e463a46a58bce0c344cc46a3843613e2350c663035e0d044908a708d3f31e4496845d0ca51a765cc8b7f1296171a34cc43918e917664a58671133a2e0427c8241059e198c19c45c38b02159a231cc6d08c610e463a44638b5a31b409480bf0b861a640228043007e31e402085bb15822e64001834708c611a46398adf115e17ac37986f10f721eec35b82a30612194c49089270c320ce411d869318e2231c434446395822e64639892d15be0104021803f008a000c1a388af0bd6118c2ec86f10f7631c41518c3d061229aa34ccb9912962efc5bf45c398da04a405f8039005a00a40f881eb1982178c31d81970b851a4e63c859f0ba5194e63c8a7114d60ea42798561199e15aa325cc3d0ca5178e00f8019001e0034060819b019215040cf45ad807201040168029008a31b405f812900860d1c2d685e30d262b7c1fb8ac10d3231ca2f1c43918e916b6636869d18da02fc0948c730c9631cc00685ad007200b401483470bc62e642f045e383e207ac29881970a52178a325cb991296192a34ec43918e91a6e619851d05ea08941a0469995be2e643388003115e1ee43dd82a30bce179449083410cc617822f3c2250bcd1a5e1a084f9128e24144cf46958a5a07aa349cb9912961a045df8b7e8d0307c40f5819719822f04319467fa13e1334850467d8f9a1eea2e8c9db1a1e27621fbc1f103d614c40cb852907ee17446ab8a1f0cf724b45344671933635044cc4669a1ee0e7c87c466792a2288c48289028ccb161c3228ac90cbf33b4205464f8c9e31b2324cc710c5230dc324465d84ba09943db465b8f0e18a232ccc6d0fa61f3c327463f9732252c31f46579732252c5bf4655906220bc19c45e3868e00342f146538f1a217a314ca1f0c51177663a852d0bba0bfc1b4465183d614b429d8b9907a62e0a327c7271a361ca2326c82d10560ce2325c347001a16b41e98b7c8c93217c534882d1056249c19c4647832e096c2e24645915e1acc379464398e622bc46786b3113118de5cc8b7f12a631cc31b8b828c83252c5cc863b057231cc45785870b5622645be86b707a6090463c833919da0b3c2058ac9133518fe5848b848c7b08e4434463b92962e640f58bc116fd073e0e783388c6f22bc2d586f304821adc19c463396120fda2e7cc73115e173a2f5cadf115e1bcc21c87b904721adc2f587ba8c630ce4316c2390f71169e63988af0b4d18a650e83388bd71f243e385eb0671187663888691a66218230cc227054a0d022fec6f10f72089c15284f90bf918564f089e3190917f61a08911133117d63798d1b0de117ce1b585cb05ff24bc17f45f195922acc203422984520d022e2c5c518e117be1208338861308a427c8341061226622f6cc27186232122f5c947124e27422f4c49119b2124a2e9cc790426174a2f3c309068117965388d4d14d517865df894b07a62e1a231c03f008a01040158029006e22bc2f0843918ea10fc1a3800d0bb22f145cc84630b76178c63c4463915e2b0437986f10d6e31d45e285d118f224b43dd87f308c617944a3833904822d0c1098c3f0ba9179663c8c75125a276c27c82290a3a29ac1d48c3f042615822f1c5ad0ba117861f588cf0d6622622eec1950a5207ca2edcc7513a635044e845d9808216aa2c3c8af0b0d175e44e8c728b8714b463a85290a6202fc1a3800d04c6094c2eb85bb0b8631ca2ebc52d18ea14a4298803f008a0d1c63988af15821bcc35b85d10bab31e423185d38afa15a22e8c4fd07ed173e413889c8b9b252c5bf45cb98ea0dac66d836686d70dac63a45af873e16ba2e3c43918e902fe05f869318e1171641385488b8731e41fb84fd0b5b287c35b88310cc1118e22e846307ee31e22d5c8af0ae116a62b28c788b4f161c1f584070d662b2437945a5928e1646483899a8b0f2acc35e86f28b0731c434980c08ae3182c5cc87b88aa3123424a80b509920cfa2a5c1950a52079a17aca6905ea29ba2a4cc71186e217a2a2cc79103e30345f8454398e2062413945338f160ce2297c3590eca1d72292c92b14d114765388d3f14dd14566198a0314d1144e53d8c2914d5142e5e28bc703d513f65888b13067113e64f289df068113de23484f58b3e1582279c5a1188231c2272ca7909c913a620f840509cf0e941d3833089a3134452584e594fa0d02271c14102860cfa26fca01140a0ce226bc0bd186e31c226ac9d718e91346523830914950e5e1cd83970661133e1b88377067d12d688c912887c30f847bb44b387c23dd2257c3e11ee512ae1f08f70893b0f847b743b387663a4224dc3b31d1d12661d98e8c89130ecc745448587663a221dcc3b91d0512061dc8e8088ff) (ReplayFast.packedGroup 6 0xfde63a83670a762dfc5c1895304820ce435b81ad112d04ae1fb8041008617cc0958c79003600fc01d8039008a00b4017802900560d1c2c38c728bc715f42b245878cca161c636864119da31d420583670a762b2431b43f798e6000c0158029005e00fc02280370082010c00d812b18f200ec1fb836b125e191c2f88b99115e111c08f864f18e2178c32988cd017e194435e88988ca731b434880c28bc7193c0158029005e00b401b801b00760fdc2e5803907d607c434885e28ca324bc20183a9187a29b2327c045008200fc0218b99088e16ac001802b005200bc0168037003604ac63c803b07ee172c1b5892f0c8e31d41b3853b0be200e41a3864f194a31b434880c28c9f2e641f581f10a7a065c10d83410336090458583390cd5191e5cc85ad0b4e31b405f8ca518e631c42c3844708060ea461e84e514d90fde015802f007e010c00d8041173200dc022802900060d1c1fb8c730c332e642f882ba8be704ac63c85bb005200bc01d801b033e0104021803f006e01140158003068e2e641fb85f118e60aea2f7c671068224422f3c86918e1177622e85628a8324a41678b48857722bc33889110ce60aea1fbc5f10ce216b42d38c6d017e0ae46528c7318e222bc37986f10d6e1694488833910461ee430c863c860b1afc32e8b4884a70a045a6412b805600a4017803b006e006c129812b060a04ac015802f003600a401d803704a62b740cf430597322b7463a83670a762c245c142fd97322c245c142bd915e1acc32a88a0857704141a0412b8056006c014803704a61a4409580c3057a0d1c0158029005a00e401b801b0576094a061c01b007600bc01480210032004400680c3019317cc064854106090af61a3802b005200bc0168039007600dc00d82530d9a067a095c347005600a4017802d007200ec01b801b04a61a4409582fd057a1a0463a42fd87ee067a129cc6d026e329415c8c7118e6209c45785d6833f31d429683668253285c5108402803704a43218b990035066e17185d5169104b633490fc803b19a487d401b82522b8c00d86a9008200e4016802905fa00a401680390252094c12f81f103d63304571812d0d2200ec0178021003e0064007800d0186032400e819f060a066c2f3834700221b342ee45e796122ee45c142fd98f20d1c2dd8c73115e1acc2d58899112e097c0d6823b03d618ec19c8c7512a614ec5bf425f91ae31ca129c1290d2204b43548ae304a600e40168029068e097c15d8c7318ea00e40168029068e1acc17e86511062228212fc1290d222b8c01c802d00520d1c3668c750d2a14b40f6864718e5006e5cc801a844330bc6128c848037006c0948221119e31ca110cc73008a010c01f81290d2204b4354801b04be000c020822104a6041429e821b06820b8c1a387bb0cb2047c3dc8a71035e0b745c145e592a62e0229fc4570d25088600d86a9025204b43488041008a13dc1298105044231ca27bc8cf18e508860228043007e04a4348812d0d52006c12f8003008214f410d83410baa0b8c12987bb0cb21acc3dc8549068e047c29f8a6b14e206bc16e8b490bca31e427b8221113d179661e8c708bbf15ac667856089ef31e427b8a0685bb0b742f7453f8a7e177c4678c728bbf1a440968253020914fe348812d04be047c29f85e48a93193c12985488bab0c2c18789988a931f1c3dd453f8d22097c1718341043631cc29ec8af0d661bd2171c2e305d6266212fc6d70dc6097c685872e888f22bc082431f961230d43c28b4284a71b54370872c823b13e44a5899c821330bc46a8c5a820b1eec15187b8818f2d146ab8b4880371aa4094812d0d220104021803f007201140168029000600641a3800d01862b8c063801b088e14fc0848ac1020a047418f8c72823b00a401680450072010c020803f02521a4409686a9001a006406180c70036111c29f81090a9231e4560810518ea2e64571800303e207ac29a85e304a6098c63988af0d6616ac37a87bb04360a8c1a086a50a3a0ea408e44458ebe1ee208fc225023d0ff615982a50f6d0c7e5cc88af0d66235c2d586f50c9e1eec10d873907fa0a8c31a83410bbe2044407831f1332244208ecc790ace33d42b0410597322b8c4a5899d020a31cc5cc88af0d66235c2d5872d0f760a8c351410583e207ac082836117823304222811d0a7915260848129007200b40148347057631d415e8c7305fb22bc35988d711310af65cc8039005a00a40f5853b16122e0a15dcb9912961a041278c7284bf1b5c371872c849f22bc35988d716fa228441883d2821304a4096800d00321a4406180c9003a0c1457186a90082010c01d8039008a00b4017802900060084008854918f22b045cc824f005e00b40218041004200a401c803b025204b400680190d22030c063801b088e032400e83050a922e6456082bd0d52011400181090d9d093e63a86bb0d2a14b417f82fd03da11a40ca8c7111be31cc45786b30b561cb43dd821b05460d043528652823f1a941a0410995c604b43488c730d66235c39386d118e622bc0848671088a047c15d825f04b6093c0f685290a62175432e85e70d3d1b464e289b913391b3e017802d004200a401c803b025204b400680190d22030c064801d060a15240f881eb032e14a429885e304a6098c2ea454995c61a441a380110a922b8c366454998ea))) (q (q (ReplayFast.packedGroup 6 0x31cc5df853682632b043278c73026231e422b8692826331b45cc85a7178a24b456f81310ce21ee463c86f30de217ac35b82bd067209040cd8b43042615f41a085a10ace07641d4851c835f31d432d8ae30c6206ba32dc43918d918f617183408c6314fc63c42c9823e0b344a9899b120a0b241a081d714e106be56085ad0c9e31cc5cc811f035e1ee429e8735068217844828953133517862e28338835f1a2c0d7851c8b8b1e241208bb7033515060d6823b06710b7622e85d2857b241416e82bc86132ed42a042d38c9e2b0418485ad17322b8c638868f023e31c461e851d14d606bc17182d306720d043c5822310c608ec3dc4309958231b409e82b918e62e64184843918e90b3616682d513350c264578c7115be19c42f0813104461a1c15e830918e2208c31e87b886130ce435b86630de50af649382cd14e10a9661e8adf125a04c4535868709f2252c4ce4131823e0c24378411d857a04c408e8c71054a236434785c4854b047463882a5104e31ca152c131023a31c415e8781186e00ac0228041006e00a40608c6d027a23745cc87f310ce0a943de45c598e21e042e28c728ba324ac31842bd823a31c42e8868f0262236461b8ae3068e196c00182f506821cd415e8c7508721cb43598c728cb731c461b8a1d0c5219343c3885e857b2b8c63888d90d1e0af22e8cc6d0cb604746388037005600a40608347000604c4636813d11ba2b7c15e8687068213e449084391296174232dc43918e9088e11382230de119262c28234857b31c415e865b0c9104c65cc813118e5189e0f88cc103d517b661a84fd0bcb2d1c69e8b4a8bc313e44a5899c845731c43478ae3045631c461b8a1d0c521934316885e845731c461b82f514de29a41a0822b10ca24ac32642bd98e230dc17a8a6f14d20d04493822b0c9a2192098c11d18e2209c02088af00720114001802d00520d1c61b85e115c61acc464868f057a217c0cb81f102621cb439a834105ea18b431445e1823a31c441388af018200dc014802b18da04f415c85d6857b31c432e83fd10cd0ad63b3875c823b31cc08e8c75007e010432080c9008a010c0018347056a17845718439057a2e6408242bd9732233c3598627068219043dd87f50ff2344429e811f05c61cec15e85e50bd90af65398a1d05790ad608e8c75005600fc020864101920114001802f068e10ec21c843718da17d435586b3157a2b1c51086fb0e721cd45cc82b48c6330cc27e8b468c4f075c10d872c8bcb0e8c62a8bdd1141178621c8c6c86c343441c890d2856b233c08287bb06821fe42f682b5178624943188c84856b17b462d8c85150e29cc48f82bc823b00ac0208641019203040218037008a00bc014834706c2000c15a8c73173204143dd87f50ff2189c57188cf0d6617941a089210a6e2f2c08e8abd158e1ab42f68c85144218c215acc6d027a0ad463988990d6e2e642f0436186c231ca320c8af18e518c65438a728a6f189c57188cf0d6614dc2f2c1d704361cca2ecc767067114de1a084f91242252c4ee4361807e01141b0864515810d860648037005600a4060834718da04f415a88af11321adc5cc85e085bb07641a040c981820104021803f006e00e40228003005a00a40158347057619042f286650576000c5cc8ac1019206540f685290a6e31cc2d584470bb103263208ae305ba32fc0f68c73178e0d8429e821b019218c216ec64115c607c40f58c730a16065c1b0853d0436032416e466598ea199432082fd18e519965cc8ac105611796015803f005200dc06082bb008a16b2158cc730d6614f410d8665197e0ac40f6852d0a7616ac44f81ad04760ce458585e48ccb31e40f881eb032e065429d844706820b8c2ea819b168a2c3c2d085d285fb1acc17e82b111310bf60f586950a760bf232cc45d0ad518c633882dd0cba047c1a086a1120a18c2064c92d01910b76223811f06821474350819b05ba1ee2329d09f21422d945b3834088c724b461984628ca306540f882b118e61acc44c4641915e31ca15dcc6d055a04f2064c7010bb5030e09e8c6c81832e6415d80c118e600ac0148037003617cc017803b0576172c0958c7506ce2f241b580c9007e010c2f88041008a000c1a388af0a7a233c3dc81050436047c1a0864118f2030c33589111336254419c82390482066a061c02f00360aec05f802b08060ea4061870d0a39193e4578c728c8f0d044888a4e8c8324bc017802b068e004432083f31062195427e86668c8324bc05f8403142630cc53642bb8192010401580450036010c001802f17320aec63945fd91b223741f545a78ce219cc48885a706821fcc3de45a78ce219cc2d345f398da329409b45a78cd6169448883390ebe0d0215dc5f10575161e2038ce9080503260648c72818302fc00d803b0042006401780290022003406040bf817e1a4463643f7a0024052167d067071e41a212dcbbf170d0076879801c819300ac014802f007e011401b80430082006c2d385f1025600ec001802100320d1c008800d0c8a31b405f8ca5018217c445786f30d6e234c5cc825a81830324060425b98e21ee42fe85a506721e1c11d88688257006c0208043007600e4022802d005e00a41a385f3025631cc5cc88af0b560fdc4578b990c76252c5bf8b7d178209040f6825b18e2233444e8899035a1b5c19c82cf0ce1) (ReplayFast.packedGroup 6 0x29322f0cc7917de35245fb427384e631c22eac07f010608c22e8c08f011608c22b3c56718f1173e63a84cf067e01842e545c598f230cc5848bee8b5b2c04581833884a731b439582530b4f1cdc1a04549841e0844198453798122be45fc4531925a29ca281c2110131118e4af896506710d9e0728c6c860b1324265833e859b11d423983308593140c2868c8284d731d41b4836d19362b8c636425f93e627f41a04257949634e4526425398da1cac0ec8726849f09dc138422584d609bc04e822184f20cfa0d5c29f112d04f63a4874b190904de5ab8b5316a22d541a087430e8a3212095d09f16b24282063cb9112a62df2060c231193e08d2022c4cb02f6124a020c341000a138a01fd003146500e633586f2806f20244028c84805f201c4068c84805b31d40cf852d0d2a0d8c0f380d70057025c19f402998e620bc44b401b805a00a41a3803f008a00e402080c1005e006c3218c790b762e6463988af0d6616ac44b889904be07ac5dc8b7f12a6150431b8ac0803700bc0608041068e031c00d8c790b762e6463988af11a616ac44c889d04761adc19c8953176e2dfa00dcc6d006e00a401583eb003604f2063cc6d005e31e40608037005200ac1a3812b0576047409e8c7118e6233445785bb0d3a2e6444e882510460ce44a98d5516f9010e4a88338805f04dc017803b98e622bc0d5402f826e031c01d8039005a00bc014834700862e641108b990c76252c1278c72844331d41b3853b16122e0a09dc6b51551010e09b80c70082010c01f803b00720114001802d005e00a401583470022067c63988af0d66095c6388651059a04ec1128ba5173e251c588892904422b2455989910816288448142218a7a088412982c8844b195444b413b833e31cc457825718e2194416686b308c61acc4578b1112520c1434b87350df6089409d44638caa225a1fed0e721d2303a09bc02b005200dc063811d025631b409b8ca518e217f42e740c79732031a129c25316850bf663988c9104e226a064c8af112d031e06388af18e5031e06381ab019108ae4a98b1516f906ae63986b3119e2262063c0c9008200e40228003005a00a41a3822b018e22bc63940c7819206ac01c8041005a00a402282fd0d7e197432881d7059a24b406342fd98e2095c639422b98ea08ac17e88af18e50bf632e86bf07fa118c17e8c7288c731c43478c3710c2218c12f882d0c9a189c2e8422b845622bc639422b98ea08ac17e8c72845731c411588c918e511163b68b2e859b142c29882b1997e07b20d5c03f008601140018347035622bc63942578d662324413889a83af2ed431f41ab98e61acc0d58655112d06be5ad8b5f190906ae35981570d2e1cd457186fb03ae118a064c02b005200dc00d8c6d027a0aec15c8c7118e622bc413889c81830104021803f006e00ec0228003005e00a401583470182032408e8b990c9e16b40d581af020a11120d7c5cb020a17c432785ad0ce62e643dc83410b8a06bc2f8890512a6266a0d7c3390cd506ae015802f007e01140218041005200dc06080c9023a16b401d80030356172c30c8c72835700ac017802d007e01140218041005200dc06080c9023a06bc2d68b990be200ec01c8003068e06ac015802f007e01140218041005200dc06080c9023a000c5cc864f0b5a041422241ab98ea0dac1b3853b125e06ac32782b0835706ac2238c72835731c40d58d290f16095c2f8811f059a2c2c5a685d50682075c5364257867219aa0d5cc710356232463941ab8be2047c6388257035a06ac61e885e84af17c4638868f187a29b442f8b43059a095a27bcb0d16160ce212bc257067111162f885ef0ce50b4e27c899c854b0d9c63a41af854a00a4064802f0082011401d864105a631d41b585cb06ce2f2449781af0f06031c5cc86be835f2e6401780c9007600a401f8045005600dc060811d008617c432085f5000606ba18fcecb1dc10c2678a827d1e2d0b4e01f8045005600a401b80c10192047401780430be2010432085f500060d1c5cc85a685931cd4110834109f2248c4d0830b16990a965cc82a484431ce439d8220854b03240608041008600dc01d8039008a00fc016802f005200ac1a382a5059231c41848039008200b401b802b005200fc02280c1068e00bc01d804301920a941648c71023a1a3c169430998ea0dac2e583670a7624bc18f42d3861219741fe82d30c3a097c3134309915e31ca169cc71186a1e141fe86bf10c620b42f642c9823a1904328865d0d7e0b4c32086510d7e19742f885f50ce20c2416481ab088a0ce2169cc7506d60d9c29d892f018d0b260948add0cf50a960158029006e0304064811d005e00fc021803b008a000c15288af18e50a962f885f5035f047c6198129035e345c0eb863d14e506be619869b14da2b74497836a827730cc50e892b026329cc68b8a6c823b04ec63640c98082010c01f804500060d1c08e8b990c9e03240828131054a31e45cc8ac10b5a047c27b8ae318e2193c3dc868f059215040d782d30b5a1a9c34c42d38a9221a442f822318820d041718a710afa115c1d4856a854b04c43278ac118da31c41698b9905490b4e21c8c74819300ac01f80410086030401b8045000600a41a380c905a62e642238c72857b227c63941af8a8231c43c68c3d10be075c0d585e1068104c60d781310b5a)) (q (ReplayFast.packedGroup 6 0x15fe7038e1a878b366c1e244b59b320f12225c4b50896199c887444b8896445a25ac4b50afe199c886457f889644521b0c361219e15fc862436186c24362259c4b3219a15fc86144b386c2435a257c4af087e4192257c2cf20e112ae255843f20c512ae167906e8933126425583e51f2912ae33d8fa2893319a47d84489891212641f28f92893319ec7d044898cd23eba23fc47f09120f947c844898cf63e7a23fc6691f5911f623e847f07ca3e3a23fc67b1f3911f63348faa87c30f8423e86a31eb511f63408f6888a312cc22886a31eb111463408f66884f12bc21386a31ead109e3408f64880312ac20086a31ea910063408f6287ff0ffc24c80e71cde11fa1ffce931d310f5e1eb848908fa114473643d79d263a5a1e2c4270cc60f1420083d707fe1a42221cae318da110c56f8c74889315f42c984488b4325544ad894b0b8e100a298c5a10a6108961128c708a070d5405e850282d70d640df818f02d5186649186188cdf106c357466186aa19bc33047838746315204cc355013e02622e6cb990b9919661aa80e1017a02622fecc790af6196229bc3470bf90ad61ac82b4849f14dc63c413d98e20624127413796a22d4c09e813682132b4c56f8add06ce102a01cc6b70071002600481088f0316ec5bf45c98572238a1f7c6c710360fba295c52b001210dc2dc85c88ad31bd468886fa81e70364079849083670e34265818b03ea05ec0d9456598f215a467685648be717cc08e4779913231ca06fc38b01bd1dde2b48c788ac3158463c456b8ad631e23bac86718e11dce4318c708edf2194638475d90c231c23adc00112050e7e1cf8c4a8eb300144a2475793a231d22e0c3a30b811d5644d8c728ea7225c63942d780020b5a1c7c38f15e91d464ed8c748e9f275463a474b86b205aa3a4c38d0f591d161aa8098807b0d1c01e431d800a0c723a1c38d0365151e1c885468113000c044474186b21d72136c26d18e109be1378c708597001c165427184e231c21b2c36518e91cfe1d18c5486db0db463a436386c631d2398cbf318f11cbe5fb8c788e5b002462d472b97de31e2394c89d18e51c9e5fc8c788e4b2fd463c472397e231e209ac13518d904ce0998c6c8ac7158c63c47178e5a31b238ac3550cc11c4e3988c6c8e231c9c636470f8e5e31b2386c72918d91b3644f8c7288a71cac636442b913231ca1e5c89518e50eae00485c881cf114c0738e4d0242390c7228e4f0e7a38bc7198e1d0796380c1d78e0481cf1b342158e2f1c5a0eac2158e2d0d9a039c1e58e1f1c0e109c33183c508020f5c34883ff1b32325c6cd43ab9c3238741d583ca81cf380c0738e048dff225c639402998e622bc01446ef98f230d441385e08ddb0bec28a46e981de03b419846e5884a2ab420346e390161392370c92d0a291b7e0df818f03cd14f6305853c816319e405846dd9d8a1fec76346d988c20cc209cc13918d917de1a3894d0c4a17da36bc059067d1b565db86d19706350c5bd46918d2236b2215c42b1c6d0ff61fe90ec8d9f0ff487546cd885638e21e2c3c51bb1198e3318de88d972ea45c146bf846632f411b46af884a245c52746ada18e2ee486446ab9fba0de47ef464d86aa0e6c32646a99e2a21d478b46a7a05a29fc8174397872e106c20546a5800a0cfa351cf5105723d3a350cf231e4a3c5478b8f0919a63c0234fcfdd13ce3f7a34ec85f18e11a6e2018cab08191a6646788948c57139c2b6406f80de18ac63646979726187231fc4f90c7e0d022efc40919be100a2e7cc75064210e42e744f594f629dc642444d9406281c27a8c7888932fd4501443b882210cc20644138a5a06e427f43d992b2180c4cd42b998e60ae446b8c6c87a310e421d8c6d079f1a3c39343bd8bbe31e21ddc18101810da61b48c7487730d1c2fb43b592962e444d143b398e21e14437886282372834504833882333f741c48fde80170ed434b83b307720f2473a83bd0892104c00583bb079e0f4472a8e431cae380c1ec81191c0a39143658dd6823337746f8811b1c0a380c7228e431bca379c08c86ff18d9046e6ff8ded1bfa384c712811b1c75104e2098e0d089a04847104449889a04842248e251c7a002c72b46979d263a721daceaf1d5a1a5c1da8e9e8d2f0f247388481093611ae7498e9a879311ac34b842b1c7a0f242248e268d2f394c2158e371c5a38bc7288e45196a390a215c3c91c4638841ec83cb876e38221e4c3b70826383a1dbc42b0d2e1a641e483cb0d220eda34cc3c51bb51a5e3318dea8d231a5c3488c6d1b5218ac6d5469798ea36ac0398da88d2336a40378daa8d033d740038f5e8cf73e5c0028f988cd33e943348fa5066e3e9a334cc75129e3e9a21fc66918da416c21f905c8cd3416c571905c8aff42f45cd90be87fb0ff4874857f21cd0ff61fe8c788ccf44241d1910a8897444400491128893104c709844b0cc60f3c6f744138892199c1e284128ccf198c6f6466583f2017c0f542919e2a0a4478b46639bca02fc6f3465d9c86391432dc74d0e8e0d02328c20b067d19360518098812f079c04b81ea8c830e2c19f463f9222268a31ecabf1572321231dc87110de13e2318c001064e18c231bc30f068118c616f82d68c3b2e0c6a28b7c8c332d945a644d3a13e134c85045fd8d6217fc2fb45ef8d5e1ac419c45ed97222e022f5ca451a92) (ReplayFast.packedGroup 6 0x31042b54047808e00f24adc717030e1c424a2c7390e7632124a1c9190cee291a4a0cd11149d24fe63687350d061c5a02dc01b00b600f249ec52909fd24ee5cc8b86927324b45a7431997520c645a649378c162e640824783972a1e0a49ac99d060e266a499c2f905ad24c6025803c924315bc2b6488d89f222341a048c589f22312489c4f90682244c4d148b99172268a48fc68f10d524761bf833e9237167c2b6409b8172026a44ec50119051fce3f98340840b29a444e8a73040a0d02487c68f14d1242e84c87cd0e1a241685490ab0cfe423c8494903815623a2480d093214923fe762820b1d8d162678a88791e2d0f5e36e8eb309390ede2c485c082430edc09083d691fb3eec7e848039d8a200c76341fd9d8a07f476348fb834a1eea442c88518e923e627281310a3a2494342834091ef39a40c08e6691eb0d1c19848f38ed6200c3df48f194fa1a1453748efa106424a176c91918ca0bb2476c0a5050a1afa475ceeb1de523a60bf822e91cb15f42b648e393ca21d2470cb1511b1237e78a887d1e2d1c06380838e91bb05fc24942698ede09a434e48db97322df246cc9070eb5068e48c81a291af0cd419783308e9f31d43a78d3b09a9017e02f81e8898f3de448c8f7a898b131c26248d394e6081453448d1922e2cba466c75f0e8123161a0863f122222e668489a0907731c4437883a8a8f1d0419c42098412151a290c5210a0213fa3a2d0252071026e04d8744915b10e4636489f80d61f9a17dc2fb05ad227663a892114e60c343a8489991321394537489b98ea13e41a089210ea1226668c868710bd225e20d8404911b244c4cf41a18f7206843df488b971a2e5c6424889a12e42a2443c4390d3522164968bb50ea11c363c884af025a1b3c235801d093513162628c82834f06740d3870c91071844338488190e20d0243fcb99176e2dfa43dc40919c2101243bcef31e1121d6304886d973221a64ce8d35133d219e336871490cb180c3de422998da1a3c53782f504521c5a1dac4f90682244c1da48638cea2942430c8710d0e1dba42fc4e506822484539485d8c1226740d487ba90b72e645bf41a39336068c4d1464789a2139433a864690ab13941a089111499214e2c0856290a31424209484d922e306c523484b8c162e8c4cd48498d161c5228fc51f09fd211e560860b0cee22dc37948458682139433a8a4c90870b7c198483f81d203ac198426f84da32fc137483d843e08743c7483b8f0a1dd241ccbbb0e5920de4108654906b086410b878e906718041dc482d83760cc2415c1370fea18142b448218c060ee222cc45b08b20cc240fc3310a92203a40bc173102306443a5480f82e606d43a54227832e1e2c13642018402089c38b48058ce61cd437b47ff8d8a2ac43398735115e1bda3fec34109f2248c3a847fb95f62bf419c47f9866215240b547f596aa2d5c1a042b1856207aa3f7cb93170d1fb619480eb00911b6622f86d88fd70a9c1578c828fd3230c45287788fcf011c07581b700791f964648c708fc3158410f821d06611f6663c857d042e158a3ebc2e105ad1f5615c83ca8fa7063c3a542fd83ea07e419f429b85360bf2024c049038200f23cbc6c10e291e3e19d833d06611e265828b0706711e1e493875a8d5f3f8c7fc43e587ca3f32351cfb71f991a067db8fd28cd31a0433446919e363cba2dec5bd1e0919ee7778f048ccf3bbc785457f8afe3b82227c44f1d79198e7518ebc8c73113c75b449d9d463ada23ec4010d463f92200c3e50cf63f3a1f2c3e5080211f424e8f8087cb0f947dc44018c7210043c78f468c73171c3c48f308b8f16fc3c38f1c8b7f16f43578f068b7b16f43488ef08b7b15fc3338ee28aff12143318ecc890b113c2428eb8889f0ff42278ea4874722e41d18abf174a306462a446f979a18e215fcc4d16d5015e15f8056860716fc181442f8b7a10ba1cac5bd07290bbe2de82ee816716f405943b7876e1e5a1ebc3b71c660f5c2e38e4a87fb0edc237857f1c690d861b083fc8f270d843c947918f221e4a3e6d09d215d1f2e84d90ae8f93427485647c7a13642b23e2d07d21191f0e83e908a8f6f412c25547b5a05640fa3d9d029207d1ec6815903c8f5f40a481e47ada002405a3d5cfd91fdd1ea67ed8fee8f4f3f6c7f847a589323f0a1f0cf3b07c11e8e79e83e08f433c4c793479f9e223c9a3cecf131e511e6e7748efa8017002c76c479980163b5a3cbce3308dd0ede3cb83b71c151e5e7038e1e88974404225449ba1fe112a240d101220911ae87f910481cf039c76043ff81ce3afa005c0e700163b0a1e4c3ff1d4d039e3cb846b0936120407383c91ce51e5e1ff8eaa8f2b0ffc754444ba206112a096d0f502590ff687283fc8f27438c1fe46cfa1be1b3a1b0d0bb06c11e4685c8360896742dc25944afa16a12ca255d059095d10fe82b84aa859f4154167843f20c10b3e167906c8d473f2c33dc3e51f6912667c3849889133e14244447f9f0611fa334cf7f08f90f9624e86690cf63df41f28f8c8cf719ec7cd46698cd23ea21f0cf4d07c111467a58450884f3d2421346819e8a100224ec78f093a1a047a186a31ea51a063408f608f1f3cb43c4cf190f0f3c0c357ceed0d233b7c333cec90cc73ad4242c44f1d4111be72483d6889f171c331848508de39ac723844e8cc73a4c74a45c79c62)))) (q (q (ReplayFast.packedGroup 6 0x27565568a0b155125ae4b58b7c84371bd410d86f28f870ebc3a947a58c02269225ac7a5096912ae25584b488ff12ac3e14427884e11fa1ffc3ff1da5131e0738ed4896b275425a449993aa4222244c489098e12647e24ad989123f02513c4891f7d10fe824843e8ffb1ff463a402d944e00b254dc14d1535253e0a5894e8f8b055c58a87c492772edc584893a928f053457845d78bae31ca46cc94711b126ce0df89b291c3254c47047978a0e2e6c30e466d903619b43cb4817836a205a3f4c7e918e5012619680488d632564358452f82ae14ba50ac06515b117de30185f69023137450a446d88da20424c6c98d1d8d198e3ca8662827331b405d8138931326246384b5192d625a419c4b3598661c9a599cb9912692cb648b8b9113352cae6068724965320743914b2780d60d8a592c60713412c8e16682d6963f411c21f4b1b88c631d22a2cc79162e151258ccb0f1612158a589ca050d161472582cb990c16266a57ac93506811da63b4874095e7188427b46b18c3e1ac2578c12f140224ac54d4abb95760e3a577cc190e7d2bb6297833895d7119423383308bf317e41dc4ae98872103a297c14b024a20542974ae78c1a266a425c91710952b96636813919320472571c7a50f852b7e110826c95b3038c0db804695ab2a5c54e8c82959f31b409c8c9b01852b2e03f808304652af61b9826a956f2bdc5da87ee93af40d4167c9d7208a0b3a55ac8af153d09be012801918e2088405d826e805f3b140178ec6829f3b141068ec6811f053c39e8c6c811b09bc638408b8116023c1194085810a023411947f78dee341437c47f38fee1fca165c20705951b8e7628ec710061b8a557c82510460ce2555c2c106812a967228e43029e1b7463645d1810a1742551c8c918d92a8660b873e916731cc4598a9f885634c43a94a9d9fba2a3c7ef4a9b8b5a24343ad4a99975613d254bcfdf1fba0e0c54ac69f18e92a4e7ee8ce71fbd0e1e1c1838719052a3e4f3838718e92a3663988c70e5125be4b78fde92af25fc7d9404392ae010a2e8c08d046103c607885d1067d2a265868b7a950b31cc1e58d1d0e512a0e3b78d250ee52a065db8b0d17050fd65da83f4929f137c4334337866e253c63a4a758c1622f43dc4087845e021c11a4a679e123c7a242c60b0909076e02681f903b5088613b822094cb31e42cf82130ac908a6638895b04d208a2325c64b18e12276282889c8d433c943508eff1e11298e619824e94c317fc1dc4a5f8b12237c1a04a5d82e6076a4eec4fd13b9038607080e30661285626d833f16ca285252dc063067d295e4ea908694ab14b40f34a53822a043c1174a518ce60d0251cc6c90d8e0ce251bc133195204d2519c0bf14d120460df8810946303246394a2b91921a72514c06d033d27f64fe8a2798ea018c29682a500d21a52512c0610be5288e45586770de5287e40e8c0d17f528664138c3517f528560018340942724ac3ad426d98e209c4652826c941b01b463641ef83da32640f74a09852e08ba4fec06d005927e61c28c8293e32e645c3429f853e08ba4f7cc7305720ab445b83ca93db0ab40f349e995f227766198bfa839f0fac040813282e305c416a81ce93b731d434f8fe6873b106c1ce887a8e1f30d4395451f8a02147a2d3c7350b4d114e63684531a2a1c3a057c22f015e08ca4ecc145028e320a2eec77117261ee2039cc790af61772037c07300de31d24bbc08d010a08b24a0c57d1235242e3618621104107d60c581f503d923de60689428f8b24644c3875a8f6f250452446ad8d5a242a386c6ad0e191e964bb87b6859f25dc167479591ee1e52334c4c70cd111fe263847e8913131c244444f898e1e921ffc8f707fd0f2647b83c8878b0f1447b844e81cf23dc073440191ee131c1e2840087cb0f1447b84c707c916f647b83c50b7916fe47b83c50b7d11f61e288f7098e11f47fc4639878a23dc31c45c7878a23dc2e38f2e87fb23dc1e283fc824323dc1e281208f37002c3cd47918d5a1e421b0c6ad06c11e4e356879289671ab425944af8d5a12ba25ac4b50f891f0e25a87c2887f25dc21f44ab92ee413425549d7896a41e24eac4b520f5274e35b86b90671274635b86b907a5064e0c9874a8d331a6463949cd832a09c2358c6b11065272e1848f2291b324a446c49c1949234d452549bb941e284419c49b38a5206440f349af98da039409c49ad8f82348c3dd41f183d2331c0f845d7904e175a193c32706560cc24d5cc79104e30dc39548b7904e31c244ac68714d91b76722873d1c8515fe639882718e6232444a4485916e1ee21bac3c511ee121418f857f0dba3aca1b9c37306ea320a4b1c96313532b4c55449a7899e0bdc1b646138c2617ec1dc4997814a09e411b49038b1e240a4cacc7308561ca4361865493271aac7e889919f663eea4c6c8071d89262e7f38fe90d563ecc3514975825a1b3c00e897493131d74695869c930f251c4a68338930b208c639498192962e024b9cb9117091e662218ad30b0d002e47b879912f625cc005497b83fa3a7a25ad073161e41d21e2c3c50c1e12d24bbd0511592413a4bad107089525ce1e480e6860f180c1ec8307133925c629384fe92db13e412f85ca861b0bac1868a7080bb017400d803c92cf0c341758a6a8a5f0ce427b878b0a5d068e55681a290c32184638495d986e) (q (ReplayFast.packedGroup 6 0x2e444a58b8693d3280c4f4498b9f9231d47de8fd113151cb6570872c88fb27fc23e4cb384ea09ca54dc917148d24fe3db84d08e2720bc41884630caa24a454d416382ca058c2d387131a1a24fa658cf1505163c5a657cd170e25248e5a88ad7155117e630b85f9067117963fa8b4d0bca248c3c28340995b30f41fa4cab8f0a1792429cc790732214a31fc8690c0e18fa654c38b0681329e0bf8a28994b280c49588e09243165c4904c8f87ca1aba631cc8f0671135663a84d51a1a1d42480d0351201093e1278c7298c324b4630456b98f215bc2ca856a98c32b74367c68f187a29aa00ec6cf0039310e63c856f0b2e1dda514c59318121232349c8bd0ea5093e3498a03049d1ab663186ac86eb318462183748e1b318c38646af94521aba3d6ca290f590fde51483f6878b310c1e243e5988631841f245bd988631842de45bf988631842df4639988618e22e3cc4318c2171a090cc4302410c7e630831e8f3731843cd400b98c2002c7748efc825b318c096401d98c60072651ca291ff932866308ee6993731847724c9994523ffa127cc990d2605fc27584e1106220bc6158c9b18fa13ac270824e99331a4c0bf84e109d62c2464c848d181230cc5fd4c9b8a762bfc5c88b869933164c2be872284b72e4457f894b04b5093e5848c330e4e093c2c9848c992f20bc4188463170d3256560860f0de52136560884c88fb258423e449782fe15f424b4c8f89ee1e2c5a1488198ea2b7431087568d27323c440869318e9323e6388c8e99270d642734c8f98f213ac270853b02fe15f463e849719f6323c63a8529192330f457b892d1699323e27584e109de13b42094c8d98f215ac668856298ff30fc535469398f213ac27084ed0a761a4c16e817f0afa31f461f849715ee24b463f4c8b98da10e42014c89829210e407285f2990f1014657840c910313bc27584e109da104a437c86f1101320605d813498ff2d645a6404b80962ff263ec17f0afa123263dc6e9080511f655886bd135110066308a29188610043578c6508f925d6631879312e931de1848efe98df084c3f283ca98d30a1c6414acd959a2f5a633cb090ddd01465c88aff16f900ce01980510c4d31967e38a931f91318e8778c3f21e128a67f98a071fe922b65148c74851f0ebc35988ad0b0d0a2e147828b067d05d60ba87d298c33b6c10a8edc939731c47808f0d139520a663c857b0732158a10acc7310520854638407398f216ec1cc8072984731e4611856098bf125465e849098bb107c6274c5b857210aa214ca57212d0d6e214835a905b06f44164c598d2219a2480c4b3059e24021adc04f06b5315e77583091de6299a62ac57d0469265e0bf899698a711742be88dc932f0a5c4cb4409881633942044c51887203942034c4f887203942054b1b96361d3a626c3a90805312e53680bf026531260bb816a988f31d4296833306c53116110827287fb0ff4621ce03075e3812620ca271fa930d65608677148930be2bd845d00e633442b548dd8a122372616c1d3039a29b2615c95312b20ce2613c679045d308e67a85669843206440d8338850b133c1428372983f05f411843fd87fa048436e8e2e983b19e40558a48983319546394b4b969234fc5a54c15837e07042734c118866105420341bb837a06ec2734c0f98f211a45324c0798e622ac37f4c0198e6207437f44c7884e3c7c7994427898e109a334c4c70cd1114626384508f47131c3d143e1898e0f82200c4c708010f9626383e488fb131c23e47cd8db2141c27f46ada11e126484b86ad0f9a420c386907f025642a25fec0ef00ca00f25fbc4f307e915de2bb85c097eb2e6c305893497e72b0430586f28e6331e46068a030e6123ae0be84cb09251a8679186a10d5223aa5f8c4f90c7e18244344bef8b1e08ba5f4cc3d0d1a29aa5f2cec510163b1a555c1a115561efa2bcc5790b812f8e5a18d4f1689204684f90a116ce20425efcfdd1fbe046448e49e9981227a25edc7c11a121efa5ecc16102ca215242fc8f110bd2f5e45288b119092f565e783ba97a700141a04bd189ca2d8c343851c94a308d411888bd0cf21bca05ac0b50929134652884d08f6f29e43db4bcf84f609d46414bcd802e00442734acf81762b3a5e5c5410de509b60cb8270831b31c413b818d04d92f2663a836d19360da2480d08312012f1e7ee825f1fbd2f0e63a853500da0d8a5e0c78b0e812ef629d84e117052d765ae8d05100921ce6388c2b10e61dca263cf41117a3cfa073c4c701ce2eec75d40e781ce3b4a5ddcec51d8e3acc6654811a13e2044850453b8a762ed463a48338d7220ca44bc5bb0732225a5dcc1a506812ec6666822c8bbb22a42ee4baf92aa2bdc5db8b91170d0b7616e8c78975b1b043618338975731d4036843906c507ee0fd81f719052e9e57f865517f52b2e335871494d729a46a38a6a81170cfc11080a9010b02140458acb01bd2e96019805103d12e7e21c88d70b0d046e483811b0eb52e7646486b311412e3e35988a0971328742924b618c0a2d825bacad70886101a5b7c60d00792db63c68bb716852dae1ed81e68f6f24543db4b6389ca0d044928a7296c306644d646238c4618841b14a9b93762a6a57ac21b15e92d7633987350df12d5611a8ca3046d2bc678a828b1e2d1e8646483ca8f3b1e843ce8f151e2e3c347808cd31dfd) (ReplayFast.packedGroup 6 0x28c2814d798f1632b2562cc8121512a865628aa08d5b43743564669836e06d419845c78b8e19a262ec321083e3174690cced18a1012e0db804a9903348484f4aef958a2bba047cc6d011e320265fc96116f52db65b689d28e271c4c4f4465f874e35e2210c4210cbe32fa6bcc4e715d605d2356d0270d5935de1108cb68d5b40e458f84ab0d5a0b3c81a90192041245627287f5122a0d026bac65513d1001600282209ae726846a189989ae31fd45a64d6f8afa239e575856288df11bc47344d198ea24b42684caf95ae2922129cc6d0b4e32bc1294b31a142194c59888949adb0b045a248e98afa23a26b4cc2b0c320ce25cacac1172a35a26b5ca7d1499199e18f86669ad322ec5774d67980a1c9a09dc95515ae04ea491cab10d6a248a5b6cc3d12562c2c5b64915924a24543ac4d658e52347c3a94ca39fd2328a6b1c6b3119215e26b0c2b90e51357e71781209abb39140aa8e429973125465c848e9ab7230c3aa442388ca20fa150c5170aea108c15085c09ab3204c34447a19156274c3a94689975a1e82336c6890cd9354e27b86d08d230e345ef46418d2219a226dd09f2142194c26e84db0c810f9632e83e482eb06d40ba4d51855a04ca67ac4db092916be24c909689b313642d7481595d620a2348cc670d211da640a87688923124467a848a9a9f2bac31844538c36114a549c32118e9276e6518a9313b5352e7e88d249a4f34ac5bf8b9b1a4d35266a480e5154535261d783ca9a8b164c2b24d4192b22aba69fc3d30da134f679b84508af3204c4558754883b16c420e85789a732abc4648a8498ab05fc62a4d37918e2abc54245ad8b5a2e0a699cecf193534ae5bf8d5116f5349e22b8c7c82e705cc0c944978a32125a692cfe71945348e10b8219066118fe560863e99df252c6774d2199f2428268dc827150932de1188cb70465345e18f8ef498cf0c7c33d468398ce31e20b1c68302c534567de8fd09a230b3c7dd90351fa2343e8108d0d9fce328c806437f9fba0dfc7ef498b9316328a54dcc091535342e658800514bd342663988c715093416002865c99ff295c86e8cfe9a0740844eb4d0198122fea213cf33084d0c7619f84cf063933fe84b90a9095e25d22f1cb0f1612178a67ecbff0e4d25ce57b897299f724bc1b54579853215e2444c57d02fe1464575848c8e1b1f1c52b88890e1933e626d84dd067d18fe27c863e99e3181c4ce4cef95ee2ed44b947ef95fe1fba3b4c78b0ed1012603280e3009133ae58489f099cb2c2c46c4cc785560faa3b0c7610efe1d020bac21d02e92ca63c28b6716890b2e16587bc94932ab44aa8aa8946f139c2014a1f86721abe345866c87cb0f9420086af128f1aac7d948fb88461702440cb091866287a36dc5970ae61dda327c6a30d5d18664838a1289e328dc63644e198f2303459444d188c6220212bcc79073230ba127c52919ca31e427684ef0c320ebc63984eb049e0ea41de84f3191631d435c8a010d6e14ec4968c6311f5093e27684ef0c32339463c8c730d6e1ae427884eb09c214ec49e852d18ea13dc496824f042631c461e88d918c5093e30c8c730d721adc27084eb09de13c4276893d09ee14b463a83af19ca31e4127864f0a76214c6778b93128e331c26881590ce629f4638859304ae1ddc6758cbe89a31ae435b84f71726251c3db83cd02b219cc53e84d114921b6c4868ce90f7133be27084eb18f215f424681810b5533ae221853099d31d9c4e94ce780de00f2672c53b0a5a31d458489f099c731cc40e875299bf00dc400834099b702ec19f4c25984a1c9a66cc1770e95335630287370ad127c64a589f0973b209c5ce4cd383021efa666c60b1732041230cc619115e31ca30cc61909c213ac1278ccd19a628a40c0857099a718645848c3314061c9a42fcadd10bd334605f8a6a999b33344578c72999b186427584e1049e14ec63980290dfe20c46668c2b199d33362be848d030215c230cc619115e31ca661c9250261301e6398c21180d186630c82150ea530b62d385688c3313b42758c790c320ea42be85628c3318642948c3d09da13ac4298c79049e138429d852d18ea24b46398b1b112a251c2be848d030215c25b0c9171489225653e889496372094661461989da13ac63c8c710c320ea42be8c8c8c3331c430c48fb98f213b42758c710afa323230cc619158223ea30cc52d18ea138427584ef09e213b449e892d10a631e4127853b0cd619cc4a382dd0afa13cc2b1848d092a0e9c1d2818102ee0cc41a384f717ee2d3430c828106822aac3028b710f8206a40cc874e928f31d44968b9315ee0f344a38b610c0a06843dd876703522c6a4a3cc7906821fd43db8ccd169923ee12784e109d613bc27884ed127a214c63c853b18e6251c2968c7509c213ac27784f109da24f44968c790a762de45b8875311f60b742798bf7169a0934140846309ca30b24a3ccd31726251c57b8cd104ad334e2be848d030216aa12bc25709ca0f365ab876d169609941e648fb8c0a23ec37e4cd196c218140d083b9135a1d9c0d283390cd61bf2667caf70fdd333627985930eed332e33c8a44998f2bdc35c86b7187a32b4496878b18c6118c26f878699871a345654cc189ca19cc12b4c8b8d661af46454cbf95922ac42034787921a1e1a426c677109932f65608917133532ee5e78270996b))) (q (q (ReplayFast.packedGroup 6 0x117408d8c1507d213fc5cc835312aa04444d1411b821a31c441380091a9225545cc8aad066616ec50189190a5a369461b8c6d08722ba403683510346268c09c89b702362c5c5c342ef80da10e45d589e706dd08a666382b707d6041c07f822e822325545cc8b0914322e1c5ff83171766044441386c51192292456683f282230444636413998da31c45d588ad125e03544f9889506820e342718ae507d602fc15c826882232e645848a1917ee2e1c6028bff115a0c5c5d989f7190a2f5c45f85d6821b002455685bb06662464296845d021a0e9c1d28c1507f213fc5cc8353090e25543fc8111133504362be8213001216ec1998a030a5a2e6458c89551b4a2fdc49d8b8718da0f6c156843901ca36145d586df02720432088c06b16dd04360678331038200b2004c52d001215742dd8333182a13fc243822918e2209c1a9854f0abe0e941cc8a0317ee2204652838f18da31445d580d505da0bbc18082ff08da139c5fe8111021a08ba1c7cc711b0e1a22114c0090aba30542a785530abe0e9419985bb0a5a13fc501851f0a0a121c0b58881107e0304608827b179e1fac29540098b760ccc50189190d36110c21c8c6d001231c461b88270d1e232413488f105ea08a41a083af0c12069c43d8351158626845b889988013084c2dd845d0012167c472400988ba16ec19980090a12104a004c3330b76280c34d843918da110c61988f108ba084c21984370a5a002421c8a0318da110c61988f11232302457c89e9174620c4417844518ee2be46368a0316ee2c52004c57d11ca2e644408ca5161214040048b09194a22045cc8bf70afa30cc478821312322edc5d48b7717660e3c5f38bff1a3e2f5c53b8ab914e629bc5898b3d13ea2d8c4668d69175a208438c83ca871f30cc478891917f620bc32a8bad1042180c30987e900de2d8c1c68105117a22c427a8a73183a24bc59e8b390d7e0a7c1b4823d04f209f4121818101b207a43288748801300245c389590caa2fec68f8c0517fe229440480030c1206a43de818107760e3c249480996c60aa46b48bad162628ec424438f81ba08820d4c809006e06940d484f5071d355e41f84e893eb18244fa89a48a0314142808487179e0302667c81d1152347a63bcc2b199d11165b187f508892c566528d69175a184a08dc94b140631dc0978927162a046a588cb1111b11c963928d570e4504e663681410271347e3a98d1f0e5136ee4558db58d7a1d4a228cf1f08a134a64ac8d5296932d346948b489b0f31c461e8d869b33289c6cc4b859722252c5c24dad98e230f44ac8dad18562abc6da4db98c0e1cdc37a4a238d72288a6dbc087067d05560aa833e9b6b361c63645798d6615e26a3c68f0edd30d66a38c349b673fac3d646a998b21aa461d45bd987616f43548c589b63245c63e4daf883e321a6d6cc2b0b420d643744b9f90a6085c10c86e9173d36ae5ef838b178d36a656086010ce118fe4a5863e91db2f7c4768ad49b4f31d47e486ab1a9517b661585ec92670cbc49948fb8a12329a225c58b11f504b6096844a9a7729bc69d8a6c9b4b1b146574561842a20742b04d198b263034646443fa06a10fa2c4c5890cb92ba60728ae88d232b647ea46598d222f1a10fc21f0cb1218e53e88628bcf34642f34da3986613cc2e14da18dd22ba26b5c6731ad531be10d8340921b097c4cc486f9f9231d47de8c6f1fa23ecc3558d248d8f1b243638a390ff62434509449b902621bc427446b88d6126a511cac10c02288a67bc85319ee170a6cfccf70ac5367658087869b37048424e4d999faa365e7f58ca09b2b0e6420b8c868b870e642e14b039606208c3b1877d0e81364e7d98c6e9b23249c4704d13a04e40e264cc74f030a21a263bca391b150e3e31e838e98df1a046928ca30d3e3f243514a6588ae15f45324c3b9dd616fc62c8c770b8d20e661d883898d3344c5264a7194fa29c22b9c5950ae61592142c28505060dca112c0bb04492c6e35b8b1a973b3c5478b829118d124ce1d289328bf31ae409185f888432ac42104951875e0854637416382c631b208dc95102ae046a3d1c8af17391d8658688190ec112263d1848887c30f84244444f8f46113a240c3e1089d04b6096848088d704b423547ad99321eb26c7cc992025328664c901087ff0ffc65040e781ce3282228cf3908a1326e7688c9a902b205463c46898d1231ca6accd5918e534de69b8c729acf34e46394c8b875e322a6b1c2150ea533ae6b38c7882e7083c0b945798af231ca617c81d18e52fde5da8cea8f0f28043c346db8db631e2147c6bd051d2fd66178c78977b167c5fb4a0d95a631d42218ad7141a0a9257ec50717e9253e091894e8f8b05343e24aef88aa06e4284893c917722ec57747699ac631ca0bac46702e90a862d882a08a372bf43b4441d8a361072507cb9b1779242e4a6890a91c3283c4704c6b90462bf43c582b48c5f01bc635862e87f701bc1fd4d8d89ee35a26c5caad1351331e63689d9198e320a6c4cc2b16fd192e63888250d1a231c3254a2598da050c5124d878f1628aa6c2c09f0cb12f661cc841b10f52a8e0728aa30ea9196e3788bd90cb528ae638868f14550aa63bf8b4b05521d0248fcc3d0f16247a6c1cc790426197c6b74d818afa158a6bfc2f305ad35f605e81329af7175419f432b8cbe012e195804a8a07) (ReplayFast.packedGroup 6 0x101c20585b300f20a9c4fa89cc84e31d0c1ec800918f2280c619893b10120b9416f81110a923124198809f13aa15fc66b80cb055e0654370827113ce088450c8003094e25f44bf88f9115e23740824271801231e43a183d90afe0b945018c3312762464509865504e228644978821115e1b145354a0b96121c9a4fac599097a2af24f3cc33011a09c405f8b8884e31afc4f382708dc315fc0ca809f1866280c2968599097a286435f86e1117a2e2421580bf057209ca370c09f0d7e27d414a829d017e02e41b986e114160cfa50cc52d04f208842678063124a0da2505c06306d127d635f827313cf22f415c899493ab22bc68f49cd811a268613d8221050a200603182a4854f0a9c6594719957e200235dc92f0d751b1638c89948beb182c56088af140614f42fa83ad0e121c0c51d851c80871b1456b8042806f29dc2728609006d0f66004891915820f624c4cc790ea6178435c84fc92b71ba420540438086275249dcc79103a2caa167c2cf1a1e40d2492c90b16221952450cc79140635a41ec8c2b0d862e1c3f48ba9176618f214fcbb1053d205e41f840a901331e45018a6287b331e45018b9907b21714652865485c70b8c0984801980a1cfa3fbcc57084d1f6e56083508f47320c5e7829504651d760358548855f168c157852a835318240d487bc8e87002463c8c71104e280c2e243f99ac204ca1f9c0a5045902be08380ae875b22bc3598778871f09fc1b9435389ea04c2181c1a10f7e2d8c16082b3100213d41cf8c8485e3191c2728c6885df137c50f42ed83820d4a004c3330b760022146c1970fb6079a144c741056a060424940a5851a0a2419f40098afa1174004852d014a335c27f81c1071e086460a8562814b0bb44ff82ef075a22bc22e80a518da14b421c8c1507f213fa177c6bd115e11742be80090ac608543a942ed88ba0294636806d00122464296843907e622bc3058ac105de033c5cf82ed05e20c0c17f846d069a0ea460a83f909fd0bbe21c806d0a5a0d8c17786711a862682363c217102d0e0e636806d151e0e0c663466d917e1ca2330c20303e1184e0c581f2834b18142b481a51359140641581370ce61fda243cb1b187a318a01bc0370f750bae3ae87731a6231c2168c331017e026610c8098834f27fc63586c6823f0ccc44340a58b76002405280d50afa0ea422e86b3115e335448c852d0666305442884ff1736335c5f98ac10c1614f46668999023e169c17581311ac613cc3bb40d58afa117435988af0b7632342b18c7111920352086c1c1037e139a06ac2150ea90296004852d10120ccc2dd845d0afa214406a83a7074a0ea460a84ff1732121c280852d08ba16ec19980d5182a13fc24383a7074a0ea400480a50ff21e8c1a3866d0a5e3632052c52d10120ccc2dd857d021a035460a845d074a13fc2438009119231840d38c3d0d1e23241d483a5042a085c109876f1b0e139c41f834700d601746c680a50d8219b4330828b0eaa22f411641a7987a1a3c5cc83a907320b4422e857d0aca14b42dd8333182a13fc282851f074a11b425e85730b36139c41f806b1822311c6418443034e2d0453442d181b2110c30982ed05e20c0c17f8c4700c601ac2738cd9032e1d744c482d08a0331c41098c4905ba1fe42ce883f068e01ac01e8c110c1a140445486af0f721d946c642d18516030206ccc3d18c21a3c4648a69125e2eac10088231026036406088f90f0a21e43ae42018d1e30f453488c904d2361c06c8bd0834f1d744c48287018103562be845d10120ccc2dd8009077a1a6c646856309e6110c21c8c71042a232434782690ede29ac6c389251256035206cc609034e256c43482d1175903565d6895b04020d02052c0d501b20da2042c0a5010907fe0ff8742901327fc6d247ff92c22ada3f2c15d01111c46037806d0e211e8e10982dd04961e8a3e6c92f125a0da23d1c57d090e03023bfcc710b3e27323a4c8a918421d4a328c21504261f941e5461381aa036413545d79de6299c21343d78cc634cc1eb8c9a879f23241e740cb82fa0304065849288db06fc10b819119b110364978a6887e7035406c836e87d331b40a08ace8763035406c8364823709dc08d41a38efe2332004c52d066616ec45781a3141611740048399074e0e9460a83e909fe0fcc1fc8c6c8013068c35e800918da27bc50588af081a31b40368439115e16ec199852d042611f45d580cf027213fc24383f902d60ec46d0440d98e2209c3a9413998da07040df83310dd235f2004c009115e068c35e8cd50ffe282c2dd833310a230cc09c8ad716c5068e22e81a2869b10e463d41a3915e16ec199852d03460e641d383a50752305427f83f318da10e41fc41a38b76068c1998c8b115e24642968439190e01b42018ac901de03b4014875310620d441a1836f069a033c1a984fe834731b400488af066616ec6458cd51866280c428813909ca23e40988443124a10340d1834087f32e6c48c885119ae2b043058ccd1ad619c44cc825f11590fce00487a318e222bc3598cd50b760ccc42884870ff22b046528ccd186623e41a3853d0caa1c24450438f85be1f341a9c1bf06610d463058b991856266a0d1cac916b904e64578ccc823705f4060411180d61fb2086c5bb08ba335c27f81c1037e0b7c6ab4009821a31c40048aad066616ec50189190a5a)) (q (ReplayFast.packedGroup 6 0x182c02a8507158222bc3058039173616ec22e853d04121acc1ec87030e1223246b18afd122231c45bc8b7718562664316830d089a066a02ac5bb18da09641cc83a5074e0ea421c852d08ba13fc28388510b56060456085051736015c63684390a5a11742dd84ff0a0a141c428893308da0d34374887b0732015202bc51500ae333456085430c7e22b43a1895912a62ddc243405798e20aec3fc86e900ab2124203805d17fa03e4216805500ae10c2424cc6d00da35841f542af8be6084c624810301c6139a100c0bf08860bd20d4c6b30ca216ec0d5857d0a5a117416b84ff0a0e14145cd851f10a2069c004811f0d36158c4728b19088610cc21b8a030e3230cc6528bfb040223c45ff859f179e312448683cb0fd21afc46a8679013e06a4424847b03460abc47a8d6892030a94432c0d706c5130e17b84c28ddb252c5f842d78b762402119c24704650abe16b82fb0dda0abc345826510ca0ce2486c57d08ba06041dd848d04ea129a450c51d14e602fc17d809905d9069e2dd81a68bb322bc6da4571925e271c1b1428d85720a320d3c9e9114215c4457845d0a5a069c27f850712aa16e20d3c57d08ba30543a98c8d154e069c63840e381c600f22b8c45d10a214b4457857118da10e40368c5101ca1ca415c810b07d515c648084ff0a0e16e4560860b0ae2254c4ac80390bb1240660a8c8b019122864578d1e913b27fc6d248958afa117407e8c8c90f7139c1a6466183121982437c19518e10bd64788a6f05ea29ec53b8cdf09e9212e1fb87ae8fef209c4f447f3897a423a3f8c2150ea502961b8837701491efe15b83aa8a4b23243df42d18002149441f82d08fd70bdc1b8836e870308841c08bce8f8b06e417e81f285233c5478b829119620a1c1c089f88e3322c438c47bf904a0f2a3d2c83f08090a1645487710f7d02960528284893719d424d437f925e09aa08ccd2510de0dfc08c8cb118b11d0e082825f13391c9645f84f48dbf0ab436f46e18fe61fc214fc8bd053d1aee4e486ba8c8f303432346c5832e2f8a01bca7b006d17d66918d808b732b0442545498b3a14aa2a1cc3d11291456497892d17550c0e5f9860b0ce6041423d425d91e204c41578a7b14ee00dc12e83028907120c43d4201840231c2253c9211139111648b8444890719bc48b8a7b14f200dc3b68aab165d0de61bc82a488f71394661834088f331c45578a2a87b31acc457810507b111de17b833e82d706040b542cb920e284a07ec52d0666305427f85050a3e0e942be88510576084c2e986db0b3a139c41f806b007a30443068bcf0fd622743d183bb01fa0b2a1ecc8af18590026199800882ab31e440e8c0d0e4902161108085067d023e636808f02a90d165da8c96863f04144864319973231e458488a1186633f212ac24304aa08d218acc330bc10aee1078c48854f0cc42a48c4884e72b04305867084e322bc088425999161d4a104c8af171d0576110815d179d050e06082310cf22fca017c25904960302004c00918f2280c3a183d902862c3c61985e104e2002463c8a0302862c3c0178c3304121c9a138cc6d055a01b46198461161e0b7c48c84390dd204e409980bf017a1b641a3803d0caa0d145098b89137e22b2104c5f518f1050e1ec8743001231e45018209001231e45018271005e002463c88af1a3e1acc2158a0317ba050a138cc3316121c9a104c209042a312463682ad00da0b7c21c86e9027204cc05e8331068e2ff432a834512561f14456420998f2280c2e241438d6622bc5608bf30a7a28ec384870314dd04464e9875281c3080c19f40b985720eb2017c3d90e86002463c8a030a5a30cc49d82e519ae0b7c0178b0f08c211e423b847b0bc2085408d80c104f20884267806304120c7c636804901c2138c2418330805f0f64004874305be0b9463c8a03186624ec1538c4902860f64004874305be31e4088854918920cc41aa802f13aa20bc021402f801231e45018c3305761d0c1ec800918f2280c619893b10120b9416f81110a92312441f8331013e410413886b313aa15fc3f4841f20fe1aac86d852d0b2630145ff8be10172110c5688ae115ba101c20585b30b7201e401789a104e502e6004874307b2202466b8c79140630cc49d82df022215242c980cb05ca3124198809f208209c435989d517c22ffc602882f0afe1fa41aa907f0d56436c48c852d11e202e418a8273143224bc4578131085629dc5178b9911aa32146b4895906321e9215dcb090e4d050e636806d055a01240708331017a0aec0a184e30442046c2a188270891120e05e82ba863f14b410a80c10442018c501831f013e08bc14e8215023609e4267827b124a0a9421984370f450c7e0888330854f08542e242739e02423c79582e920060c2477586a720321afc65b80c1117a3a7c241842b0792427c15c88d5119e09cc75981971d760abc69987f7054d0c564018be516c50abe0988b4716860c5427a42a78792039c77b8f0d1e461e6c3cf8d3d09122b643d483f70f5e2b8c3e3892f125a3f245d58fd51c5a3fac0908ca1093a409418f90390cf62c7c62c8a571f7a425c6d390a9201a25d48108900817302fc05c8515099e0cfc03187cc84e3002463c8a031866282c3a182af032a002463c83d902220b7c2a48c49066220fc20f82e50a5a164c359857f13aa2f84138844315ba) (ReplayFast.packedGroup 6 0x23e16c899a8087010c5ce4055905e26ec6c6404386f60a42016cc7909fa0c52003c04318da00b402a881b1032001c21c88470b760ebc35e86b9189a363202ac007115e00b422e852d0b76214402a845d0b7621440218c6d087215f40368007115e00b410a8009038206fc60a862b1916158c54f842b13de31c409c80011afe19542ff856917321eec3dc87d10cc206040478143048e04d202ac4ff1736141c3058ac1199a16ac01c823b0fb630ac483891110ba274c6374043800e22bc016845d0a5a16ec4288043000e11742dd88510afa22bc359802d042a07040df810d0c5603542798bed19aa2e64181404389fe2e6c283860b158216ac01c83d9047624443ed4007805a08542968055008631b403680071026207463882ad18da11742dd80e50872147c27f8c430be614142a489d8810f31b41f5814109c5015e0bb80c0800f001c2be804318da01b402a802d042a117429685bb01ca10e428f84ff0a0a2ab44aa8057000e16ec02a852d08ba13fc2838955155a2e6c0218c6d087215f4036802d042a209c2b183a901c60d1c364860312c6139c459886902820a9466c81770712060c6db405798e20ab408d83e9144a17cc4ff833f028a051c02b8aa90d9208042b28c430b3a320a003c04318da01b402a845d000e16ec072843918a2040402a845d008631b462e8b99087216ec07286e5000e15f4036802d042a26144128c2b010e00b441285bb130a30ac296845d1732010c636843901ca1b9442883a9112221746c6851502da0c1c2a180d8810f22cc07183470c062084273886919b205dc0c1808701fa26e40cf4101855e31c207ec3891239038e412898518560ea40818aaf01c6139a06cc1050681010e44e804300aa00b410a845d0a5a16ec1d383a510a213fc5cd80d91152204c40c881b18e2047c1a38603066205ac3dc40d98a5a117402a85bb09fe14145cd851f00860e941d383a9005a08542be80d905760cc441f83471822080407e85d31886327c2ce87a281b315f422e8043074a0e9c1d4802d042a31c44648827130a20942b28c2b09e6040406c806f00d62084081833081b3082454f88a5116231c4080845d0afa00b410a88270aca13cc412852d00aa16ec27f8507130a30ac3478b9b00860ea406c8c51087210940cd892f03522eaa0cdc13114d62b840d384f5155e27ec0d540d998e20874638845d0afa00b410a88250a5a01542dd84ff0a0e26145cd8043074a0e9c1d4844318e2047c06c83470335087645288b1020211742be802d042a209c2b284f3104a14b402a85bb09fe141c4c28c2b1736010c1d283a70752087457081a7155e040c4838331107e01ac01e86e515cd087634788c90e2229a41e7892f1392311a104c68f0a5a082422183d10e221aec5344209854a0dbc56e840c840320bc4188beb183230ac16541ab920e22e20d4c90b124e2aba0d3c6031042188c434892f13f60d4a0cdc177066104060168825130a010c1d486c31b19010e44e802d0086204c638845d0202206c40c88a900aa085429685bb10a2147c27f869b12422e6c2828433190630ac08f86c30c0620843dd806f0c3e081c158411f89be3632021c007008600b2003c57d00aa00b410a845d0a5a16ec28f84ff0ac61a6c5cd850517ce209c5f6882f10622fac219843718e230ac38c8921094e2e1c3d1800717522ecc33c80ab09ea2702080c81318e216d42ce856080ab30540168055103a085422e85bb0afa158a02ac02d0202010c22e857d18da10e4636806d037e070410a85bb15d2158c02a88b6808715f410a845d0b76158c41788310085040601681010b76305422e8215023e31b4667857d0ac50406080845d0b762e6460a869b086e10cc221811f18da06fc0dc81c1005a0854004857d11ca158c2798be7104e2fb4417883117d61c644788c7112360b445d6899506721fa446a860304ba1ee417d890d107e120a080c45d0b762e6460a869b086e10cc221811f18da06fc0dc81c1005a085400488bd115215f4472856309e62f9c4138bed105e20c45f588f118e2246c08d82d10672180c080883f05f635fc042800308f6111448687bd04ca0b045a341018b763054016845d042a15f42b18bed106220bc0e081bf11ca13cc34d844305a20ce43018beb1732002427488a114ee29ec6158b8710d20c5c080402d805a22bc35e8752812b02b404a8490816b02d424640e3920e2b9c071414190ca22b205bc0b7015a07ca089c4fd1781040e1ac8d8c82032ecc5eb405795a6283406b8baa80ab31b407282ad0be6084c27880ff020e08cc315402d88ba002429685bb10a20b5c27f80550a5a11742dd82d709fe141c5cd8851034e002402b802d1152347a016c6b30a5a11742dd82d709fe14145cd851f10a215f40d5865103520ea41d2810102361f5444a8c4907961a643f487190aa630cc5fb857f09ce20fc46a852b00d60174608803d010a2f3c3068025077602343de8201005904063598c7111920f2a02bcc6d00da047c628843901ca0ea41d383a5084a015c45488490282040c07183310a2a1ca408085430e522a3415c81eb005a23cc376410198e21b7c0c7821d0fa2334c3a5405798da10e4036852d08ba16ec27f851f0afa10541d283a718da0394282845d00ae0e946368d2302262ff202bc11301c60cc40bb848f018204041144055915e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ed463a42dd987e30f416e8c708ddf15a410d8bb88ddb2b0460b8ba1116a1cfa245c9191b6103d61e988da81b7036c07a848a886310c44d146e5852e240a36fc05b066111162c7844480ab23ac66b80548db3360463c46c98612237c63846c38d6619cc56087350d77182c45786fc889315f42248c7887ff0ffc76280e707923a7c6648ec6885b2b0c21646af92a636b2030c06118e91a864ff89228cfb10e4221892d0bb5198610989408227049408941ab85da06aa1a2cb090689046608c8c748beb17d463c427184e231ca328cd6f18f118fe4ff8cae8c570ebc55145f9825e17e220ac12308290b6657d82d882832b1c0a045258a4a31ca2ecc5d918e5040e4ff8102879f0f3c63643ad875a31ca311cdbb18e511b6238846c8b87170c63c461f99ee31e22b9c57318f1186650086188c1b280c44045ef98f21cbc6a687228bcf2a0c6384389871231ca1d0cbf918f102861d080a0860f0cdc183446198e2179c3ba41838572060a15dc461057515c622185708ba72a7c63945cf866a227a2e4cd1f18e5171e1088d848b83299463c45bd940a2c6a2daca050d5d16ce59a8c788b4f16ec1948d94844b008400c80e081a7009c01180e081272ed465a403181a600c4049418d831a021c63882250b9d162663980290caa09c22c2c74918e515e661e890e8ac3304c60b8c848aa314ec5c145498a760a922a3cc73115e182c5cc882f0caa274c212867d0ef114ae3bd87630a8d147e63988cf0caa2a12282c78f112d13ce22e885088df028c108822e888f2e64305844687f7172423783fa89a32e6423d44cb90161eea253c419082207ea0d9c27703650a3614683f4894b0ce461585ef0c0224d42d386f4890731d419984828923209c13844879a3631ca241c52d175511ee3b2848488bf31b421c806d039d11362d985c088971df44664445815208c21dac4f9129633c41da44319a0e267a0a3c1f9028d10964ac8832882b31d45da84d0881b27fc6d243f38af231ca1f4c213179e08d21dbc43912b50e262158d2d0795097612e8b7e86ff0a341bdccc503d10dbe587845d176a26021a9cc3d0d0e29aa1a6c74f02d221a218cc3af0d7a102a18bc41b189d0a7663a853500da0a745e14315988a31c210fcb2306610286050821e861b2ed43c04307925e26f41b14303815232da135cc75088609ac64e836a85f70ae41568c73116e2a1217acb9116f90bce537837f14d90b664848a1285af16f42c48c5885a30cfc1728550859728cc061406197920a940308067067e0bcc19842c1800e31d2015c06900550abe1bd8bce854f1294249427f97be09fc56a4293852608d214eccdd06c909766aa8b7c84b33bcc4e58f0f0d4101e61d7840280eb01d403c8402848316141f942338dd2140a114cc790afa115c2b1421d86b2274a105c9e51649082678085c6817b31b405e8d5081c7027c0714201887a10d40fd41ab86621e3c5fe41a9958200e20d3c6d9054d066e22180bf0e0a31b4072814915c90176339805c81c33b1476388ff01c1060e05f871d026505ae63c88270e1d043663a894b176a043209dcab3142e04ea0aacc6d00da21242f988b6828f082c3dd414583f2018c1584141916a300c3c14139925a31fa086cc75125a2b743ab41018a2e0eda07ec333051d021e00c801f0042173a003c333000d002607e82f706c9001e0038c790012280c0aa405d9582182c378405582fa132c2474009810e22bc0038c7900aa31b421c805d13de01b4004852d17e630cc28a810d17ee31b44568c79005231e461986730cd62b043058a0316122e640808c2b0e4e097c52089a4821b31e45018c6d161e117c23087270dd228ec625408780aa001c636843900da14b40728c7914062c2404386ef18e1040e4a48d8a820331e46198a03161224dc47d872680ab001c63c8c33000e31e402a8b0f0bc201742968a030e4e30145ff8a03106220bc5cc8ca518561fa45c3883717522ecc037863d190a13d456881310a3a04343e64055800e31e4619810100ba040c0038c79106220bc501852d0fd20024584805518562e6467587270c062e1c1dc8bff1452329c5d48bb300de06043de84f50c7a32140988ad10f9a0bd4086c9f70e01040e0038c7914061712080c00718f230cc080805d000e31e43f48a03106220bc5cd87190a0e14b4584805518560c643938603170e0ee44348a3517fe2ea45d9806f026232144fb87cc8203001c63c8b090bc1035608d8084816f14142d9829d089501760038c79001214b41d780d5161e117c67986ef18e21acc636806d08720ab40e781330272280c4048c330a2a02fc05e872b0e4e29a453686d9105e20c42c98a35068e017419c8a13137e050419f817d016e122a071c17f141103561d7800718f2002429686b318da01b421c80d505760ab40e78133140602fc05e8c330a2a29b407183af0d6631b403680d50a5a14540038c79140610e41568133017e30cc53685f31736141c28481010a5a001c3598c6d18f20ebc03680d5140610e40434101915e023c3058ac10e4e28ec51e81050cb5038e45786b70d72262427e86550e4e00045148a3502720cc40be875b00ba0cfc4af8140810f31e46198c6d055a17145848bf7042a1c9c04385930235036630587ba81ab001c63c8c7116121bba047cac10c160354483808e81ab22bc4e982410f71) (q (ReplayFast.packedGroup 6 0x8c405982b9018a139451d86070cb5031669d851d14da15c44978a0f06d60f742f580f3027902065fd882f023d017605786a9051e1acc35e8c6d08720ebc05885f31916157c2a785530aba1564564812908821adc35c84fd1a3a30cc02e80c5023e182c5fb8b99105e196c4ee8a41147608c4040831f19f629b209ec6791aed03165648c6d087230243898b93127e1fdc00182fb08be04f444f8925067d020663684390be62b2427e8be704620a2c5368d3b125e24ac1b58339006a0d241b88343044228a406281810102089c3a0428b89ca28ec3a686050de108c66368183016501763a3805c818b133c1a480b481672f9c54240b181620ae46388827150902c605786a919160e9c2af854f075e1acc6368439051e1ae435b8c3307d604cc0e780bf0b060314059800701621834638882709fa1b4408f88330a762ed43c58231054a24943b9805905151aa635b86b909fa0cdc19988da8d3b0cdc19988da88831adc35c8ca509fa0ce432a81a2815f2fdc63a80af000d0eae284882d09fd0c464f987588237084c08d42cb883e0ca42034205833a0812057c0af18ea2ed4584894b16f506c61f58443059505c615b8441075502be34e8b09015e20c444740af96121b443548b09015e0cdc46d40af97662ed429d8b090d961a743598c6d00da30cc1d786bd08721454492855911b623dc615817103622fec3068bff14d229b4057831117ae2122447cc2b11b51aa62c988de8d3b1a740a5812501e9070e0c08bc10e8231c40cb82ad0385082635482088d3b26945da853b105e1acc636806d161230cc1d7833711ee255421c89250ab2183446f8593015e05542f98ae5111e31c405f878b0d3902be27180ff015d26960a581251aa515662058559080d13a619484e8934331b403680bc81c700540068d2301c5240e19b894b062e31d2365cb8d0d9523662e885d515c91b865e288c70dc1037606e848c86f714d40ca8903055a01b41bd405f855a017a3c3cc1b16c11de61d7877885ab2bec3c382d511b106760ce87568aff31cc359857e933f182c10d499d9b4e276c6924999832e06440c78cad18e1265663a89e5193126260558bee806b00d402c85f283df07ec0dc81ee92ff288463c496192c2286c5588aa88adb16042dd84690ad91a8e6928ca318ca1a8a4bec22517ca342a481c06d0a6a240a00dc01b066123de639855b0abe085419b8c8b1461222650188f68b1b31cc00342df802a0b7c44443d79abe0f5a119c33b04661e3a226c58d053210642264975865216ec27f469580da1a524b9cc730d7a2ad24b1cc73105e1a624adcba30c061ee24a0cba917162e1a43cc87904fa31c249dcc79140624ea49ec3a91406158a0f3c37b03cd24de23a84730dd124d64578c7292673f2463a87a70f56251c51342b1866e0bd206bc53b176e2ed41ed82b106c60a9406b82fc92630df41574927986e351a492cbab01ae0a92491c41f064231422f5c5eb14962464653492195fe187244ecc750872227248ecc7509060ccc21c806d01ae067a48dc2591a790b664a982d88e4b06e452a446198e2118446587248b73182c45785b90f5306a461546c78bfe26b2238c4710d8d1dde2be84570eed1e9e3d387a918ca3f5244ac94b125a186444a49138b7a047a487c43901ca243a24ec3fd09391cce3478add0e65243e46b85cf146d226e63a894b11352436036843909e1099e61f8266921313e46788912920706544f64887866e252c4aa888718e923fe3c7869a91f73aec69947a5883e1e9247acb0f176e2e1a295c1250296055c417852a91e7235c18b48e596121b5246fcc3314062fea15ecc73119e0af2466cb471aaa2d1245cc60b16651d5663988c90ea921764aa8b9910b922de7868f2281b32e6406c48b59aba342a458cc751f8e1a7c6a5485d9566182c666885d15e914e619985388efb2f943be46fd8cee1bf2452c7f5169122865c98b82913f14ec2968b828e3b1c7463c489d98ea0be45e14267832e099c5154751916a2a820cec19d0ea109a663888c90d1e09a244bc18f101d20063008cbc8bf731d42678535100217ea44acc3d0b7a318a448cc2b16f914e619b8972875714e41d5488198ea3f245ef87aa90cb25545c8825c8e5b30e446a8bb30e591d0e3a18c7890c314ec5b5485188c61c8a41bcbb5197d191630586448b232b042c8448597461dc4242478197321e02419c18102fe16aa410c507127917be2c9857b0bdd202e283824f09fd202630587b885b70b6c6bf47f99406281c36c47e192b2180459645b398f22c242d9419382ee064a159cc3f18661f8463c42a385460acc427417b8af633e43f485e902f60cfa3f4c2e719e903260648c72838707a40e181e6879f31b456e83ce8fb731cc4558c210ea506f60de832d12611f4661f8c3318451e2622b84c509251e0e4fe8c748c332c2c30c478192aa0972060c21301811df64018ca901c11dee20384430d9d1dd65da846317011d0e57f874282230444639476395222aea3adc18b067d1d263a48c788e97218427c47498f121d0e60585ee8e6b0cf450a472f886a1044204472788ea139a370c78d0dc1185e59d908e8bf7269c19f43b98bf6185c1dc472396122ed45bd471d986616cc697872a8e3322f43dc4711976a1d42380cc370e011c3e4af8d9c8e0b31e46cf85668e03280c57f8d008deb) (ReplayFast.packedGroup 6 0x2b427b8776815b0ae44558d65135a31d4636843907d61d4c35e8ced08162b240c1845f0b761adc35c84f70da214ec0798ba90f7e2eac49282a5018a14546388873097201641a58c3d067e0ecc2f38b47015a21c412f8431061501d645589ad0c1a31e463a87df057201d4199875b0d66322c60a828e8eb722ac3a945f180b21d6a218c8ab0ea61adc35c84f70b76146c06387a086172da4185860b1ae50fe62688b9918560972147cc75066610c203ac8ab0b92269c63a8c6d0872183463c82b9115601bc4d983af07f20fac03a86b70d7213dc3bb40758d6e1ae435e83af18ea10e42f88c8b051e101c6268075074a042c33489a8936722ac3a949ad875e1d4a4d4c6771156047c1ac876109ce196c3078bfc934f31d45cc89a709a2254c13849a784ba001a3dfcc6d0a7603cc48082a5031200d22a5c4fb0a951bd619486f4887b166c21e87be882f105c1908da0934b1a442c147a79f761e9a4d1c57d191922ee48c809c8f072ed43c1488b911622ea4b0c70718d906160cc81850f7506f61d789d3037a324a04eca01013922de68b88b692bf345c33348d391a635c2228cef308a125262da811e9237065429a81e6921b2a94410490386661dda47bcaef13661e3a3d3c5590f4d1bf656086fc89832ed45444187830e061437e44b9897213040f346f5866e0c8437a8b7a86e3285c1b848df95a62582468cb9b0a122df201ac1cf006919066388f010612190245cc5bb04ad1d063a08c728b07365c4c985828baf0c242eb48b79e12229e18484c68f6b26746c9447f9f7a3f244c58fd1201a15c481387b508fe1a9c81c429f91520a7a44fc1f900c60222382c5930e091bf645586fc913b15ec646489797820ce2447cac9080d15e656e857890c32fdc63a42d3933e0b4a1b8cab306e1153e7de868082f7117428481f902f50cb619681c10a9d21462848c7c8fd714d403684390fd521366388cdb06291dbe5608a9a8bcf1dbc2f380c50ee520ce1948dae905b143c4ba482197be2a523fbcdb306d2157a3f2c6b3114e356a13bc277183d0c0e13c83028f5b1df463347a79b2e160c1b4cc651fa10d961b48ce106c912c66368439144912b63598b5c85ef0bdc25884ad15bd05360a5814d106209c200bcc75002e005446b889c8f2b270c4db89a28f07118c5bd4777866e236a1e5c21505720f2a3accb0f08ae35e21fec3fd1a66326c5dd849c8213110c0848ced080d0b4617e87e5067d011602282d08e9b30fc2cf8b4c8e83017460046098b2e16741b944cb8c12132a38ec58918e62fdc63a8006886331b421c871c870f0e1c218471d98da31d422f87828e27296c15246a98cce131c21383090c091a766368e2d0dba18e233dcd3312f60482331c6290e391986633897b06e907760ee89008b132e645848b7d12b208ac63986551866178402e85888c9314ec2968b828c331a14538438597462342157c2af070a08821c0cd3d12650abe1578380873f0e7c5458a870681181677f8c668bf3320c5e786488bd7124c66b848e88a33c242284121824234cc64d8bbb1b3516fe48b8c1b186a213218fc79b063d0f1616c83c48b073fb465045719fda363a2afcfed0f5915767f58d8e8ab72b643d3455995b23f5a2abca270f4d109e790842687ff0ffc77b40e781ce3bda005c0e700150dd61ba867a87fb0ff4331455387fa1e52090c1210cc50dfe5d1837e8a9f115441042f39a760bca04ecb0b013903ce5db80f28a9b255448142b186660ac229bc90d18d914ae3bb8c788a072edc4304193841e064a049caf70125133622b8660888304942fc416b82d631e207ac0ed01e90b7e00882de882b2c1c29543f3841e225a1eec9530c310f4609284148737206c40c8c2a86ff1dc43fa891718362cba1b8c94913510dae5cc825c86931acc717431f8f3a246c1f0428b92ca0a2a16cc1210f290a2e3108536847331c47808309116d044e409814b0eca044a0b5cb0902d508c61e88406844f31cc46483f284130ffc775800b1dee1e720ecc5930afa0e8201ac035067d075e07f83ea827b16fc1044129933e111c45c834081eb0e6c28140b598da10e44d040af94fa076469d4081899a24e202ec05d010102764af8a1281032fdc63a405d815e1adc35c86b30d7a347461983af00ba03d430686b318da10e402e8d1d0d72020432a8729075e30cc35b85bb0ab6155c2a682b9016a01b422f8155067213f4368853b176a027419b8b9916f902760bf8515124a0a9417e805903d607a419f8197031602740568741168e315459081c5092503d62dd854d0aae31b421c84fd0b561b5436881d70c162e6407a81810a760f6c3dd822b066e30ac0aa82fb08be04cc32a8559124a0a9411c8767017e2b241a58059067e080c0f48189015a1dcc247822312320c7a079c3db0a7607a46628860818b0ae40cb837e816b13f436a408180ba16ec1d786b30d6e347435c84fd0aae153404040b1918e121a040cc6d087205540408a1d05b10206636806d08720bec0e7815710a2020450e8157123230ac509408184561b445cd853b016a1a7449286d70549019e0ba88d680bb1acc636805d0d7a1aa46458bcd00ce21ec1ac86b70d72047a02ec0af0d7a1aa4645855f0a9e15741d786b318da10e42ac828f0252110435b86b909fa347461980b100ba02043068c6d087217cc0bf8ac91812))) (q (q (ReplayFast.packedGroup 6 0x1dc44548c71018a0dfa25fc273097e31d224dc4e70be912167d984d484e712142ae827318da31d44968bb500ea0ad663a8add0bb509ce1c58ba3122e001c63a8273000e31d4072841f0652042463a8075125a2ed42ed410995a604220c3cc71187a061c3a540c582ca126a034c2b5018a1ca202fc06900bd1576080838a8a9731e42dd845d067a20f432f86d88a8b186c39b8732866b1adc4a7432f865e0cd403d45138b6a12dc35041718b6e16740b844fd98f20e6444e44fb8ffe31d2279c6bd10b913be4e986ba89db3ecc63a8fc70d3e3662275c7ad18b113567dd88b088632e64218438f871e133a1cdc5c9073609721c4c80317ca0e22260cb01018d0da62ae83690ae10496092812f1ab112fe57b8696896f206431144a9842a15921d5cfc718ea1a441d5447b91ae1b7a22acfbd1fa22672209c57d11d50fe6451866c87eb3c5c43c8f14804f009c012882087e305640af8bc682cf05940b38bc687c7006400f882087571a7c6cb438b98f220743a1438997a603821c3cfb31b261a042b84323963e437438641e383c62972185c7a70e890bc6294846905450b0e40a80e917b10ace5da8c90836327640d842a99472040a151c1b910590a3622b8c1505190a3e037853b0fc6079a146c5290a0e25d2140c4e70999099663c8c330e6101d613286b900ea0f746108a8484cb01d41c44257991231b2105c06f032e1f740f64201844a32020f8c919070d072e63a8c6d08720ab403387be83871a8c80640a1814223ca0dec33d0e6a2ff43078ac10de5066675d867a830f31c461e883a830b09946b641699e0222dc6384149925a2ed45a6828107e9044e176845d101504462e7865e8187206439440bd8d8a07c203ac111125a02f403a88191036224c5608677130e0ae4455806f000e2fcc35d83a305861c1c636814901ca030c1f580bf088629ac28983230c2a1c42088c0bd18ea001a080c3330b7613ca05ec0751032206c6158b9904b901ee63686e9016a0cc203ac0bd11561d4c35c86b700ea31e427e81130cc501d605e8c7900ea01ec08088ab0ea61f7c0378c71057213ec27689d10a9630cc1464101817a31e403a894b0e4502f603d85bb00ea252c2608bb50f422c2c368407b80ea04440c2807b0b7e040456087df057201bc22e80bd15de23dc19d833d074e17d422e888910a102f603a8bb5030e01ec2df818502ea2b040808169037201d422e894b0cee22ac03783dd017a0e9c1d283a90cbe1e3c1d58199049e06f44e989190ec2082c178418798e2225435c81c2817b05d422e850903721f7c15c806f191a34642b7857502f6093c06284ff03d60cec19e878f05660d5405e83f515e631b205ec06f0e42080437480bc82f72b0448c8c35128505a622e888910a1040603a817b0222115c12b83a900f60a8c03a82a9119231b42de8ac10cee0ae4455806f125a072c61e85430202061c42a87610766047c14780bf02d218ac18580c2822322ac63c8a031b221514088430b82921bf212bc07b02f60a8c03a8185117e232c12b87df057201bc1de84bf096e079a154cbb500e9095e5ca894b0cee3034501825715322702151c17b00ea01ec4a581850fbe0ae40378c71032a079c29d85c104af2b044448d26839705ec30685c082f701d43068bb518f204040e1817b17320dba0bdcac100ea2ed4080860d18f224b44a58677030a22ac638817502f60e9c1d283a909ce19a41a38199066a0fc41f181cb020201bc0c1894f1aa5072e636871f1292135430c8b0d055213e20e1cbb5125a0ae403788c9187a225463681691446039437e814907d6030c2218cd0833301bc3f38c950dee2ff44b0417b934631e2080c6b90d6e354a03dc075012606140e181b9033231e41cc87df057201bc039825708ba14242fe8c71119231b40bd852911ee189c2b5859b03ce01ec03b84a7094204cc2f48201039604020bdc1850332070c63c807504ae31c43ef806f08ba2ed428482bf073215ec4ae88ab135a05ec5868b0b13a6174a0bdc92d12960ae41fa8b49032e03143c281f109de0a8c0bd42bf8666104a0e1c07503861ae435b8bb51aa5070e4558752833301d40c287df00de06640e18c3308aa0c2a0e1cb0f00ea2ed4368419983321adc35c818500ea1f7c037847b07f203f435986b70d7231b428483af0572017427e8663057e14a40f381c3071511ee03a894b0e450fe602e8748871712a42f4430b961e13ac06283f4857f14244a582b9186624b40498bb5161218cc5a685ef032e031414087e903e213bc17e82a38f320e2c0ce87fc833322ac3a94185915606645cc818483330afc0cc844709a20a8a0ccc2bf0332182c42386fd088e139415c870700de31b4072814907d6110c06180bf061631e422e80750272147450383bc85471ae456089d309be241c1784199958219dc30588ab181a280c52389070546191c0cc818717b61d944e942a38ed60a8c3e042bf97320afc1fc86b918f211ec3148c3313a21caa25ccd250ae10fe645582bf19c631e21b8c6bd06e10afe1cc830b00ea252c5cc82bf17ea31c41fc86b90d6e10c65da84f7170d0fe645585d2857f0afc430430b80ea2e644a5825c857f01d44e789c5000e2e645bf428f9446244a033c0b500cd02b608f84df159501d63068c790fbe22ac03780750ea616ec6b286b90d6e18bc31a82bf07f2) (ReplayFast.packedGroup 6 0x12c60908ef31c323c24263842707ea12c2286d07f19021a9c191422d842a084c2e2411d842a032203fc97700fe0472041c5d50ba204d203fc08300fe08b227fc337120113c641383af019112de63988c7115e2a14215882316d9002e073800a88232e6412e424b8426092c4598c54871b12dc639413d9c5e3bac7d98fbb1fa20e1c1b48c3b027a34947228e43071a1d1c5e343e59c5e0f9463642a9a0fe02b47dd87451fa22c7c154842921061f2c4eb8285204204b480682611a4a12bc1f18ac4881f2d9c6d5413d9f663eec7e8813c87b3104420742e38c162b0435988af088e0f6466a84e505c504f609e8d9287cb05841f24401917a309a09ecd25121a04f21f2ceeb1c32193c2008167071a2bc41f244ef97fe309226ac53f18f11006775864f004e0f8c4108cb1080112fe6cb8583004e0f8c65884c6803b1ec44eb8ae3003912de0a688af17320364115854701922a1435c87cf1a7d10065528400893b386434e43359c8a390c55287470cb10c4683f9003015a4034186902115c60c4458f833513ae1a9a22acdb30fee1aac4c841619dd6386424e8c6702c1111635888e106710e3e660834086d71154806401da106007216bc2790889058616b8161071d00761b5836f003912c632e8374893718940bd449987321332242c6a9098e18e46ae8cb0871f3bac62c88b5027907fe1b9838f03fd116622d853508b2235c593445588aa1212230cec51d8e053c07082070739113663a8c6d002e01ea1d9c3b307f90fe685884ae82d305a413c8388878f15ec47343c19296238a1cec3c1078e320a19ad07f07390aa683f8334806f0fe42268037176a0aa458689f0889b001c63a4441919620e2154c3dd0551011628c8044887b0ae439443f98f0200da1f7cc6d01ca12c217ec2fd0c260cfa177cb0f08ae26aa00ec2ef00390d864968578866b0cd448284af04c20d8409643c58eca1ee21d9c97b11f50eae186902115c60c441d1431b824225ec18d43a38f8e2c7c67f439da1060e72191c7af0e8a2b8c191439da0fe0cd448284af04c211ac1b0c361069b1f2c1a6867f211d0e6e841833487173f1c63a869f0f55007609690a9095e00721bfcebb19350dbe24c87c886d7126484c434d94ae1f2219aca5721310c46813903a861b40943d942f78f361e7a005c00b0f390bbe86d8790803b436c00e4285a1ba1e42139d0dd0f25098686e801c84af19e438a41cb976a072a128c4f7112d093e17b8c708187030c63942318d7a237a0dec81307f1066e2db843c832724c4157414d829a31ca0c3c3210fd505ee35c8a6082df1f9463940b1816231ca09cc50d0899049622d81928217259422040ad934a0eaa01bc03718f2183201bc0ad006e16ec085411195ba04e2056c0ad000e042c01b410d976a2602056c037015a31d456e83d10c1a04345cc89490c36084c2be836f0ec2139449e85310ac9042e5cc82ee8213244418840ad806e31c44098d87024a2522050c94b030e0d02033c8c90d66151201bcc6d01ca00dc15683dd014210e403683eb04ae19dc560810b015a019c0888c4e815b134427740a1806e028463a892d176a252c3068c6d015a31e445c8ac10cee040463a894b0b7601d422e8509037222ac5da83dd0e9e27944ef854b09fe093c48c817b1a320ea432f8845037a1d844e940ad80ea10943ab83dd18422ed45cc860b13022c3427b89d3066a066c37e40a198ea24b45da894b07ba134433b8ac100ea274c35d84250eae066c61080ac806f00dc0848c7118da14bc050800706d6256448940a198e214bc5cc88a90c1a30f40508c7512962ed4496836f061a0dac39a8c530ba608c45948261140e1fe426f87d9043205bc33e88fe84632bbc19d8471093500de0848c7118da14bc01b800706d62564489403798ea252c1b58b99061a0dbc5da8c710a5e0e8c45488130ba61ca44658037140e1fe426f883502de19f434d403797320f746388c3d006e0ecc082868d04a100de5cc8c75125a150c5da894b07ba30f401b84f90461061e27c8874821331b462e8c751296107c638881301ca0e8c5cc836b187a0c34496832910660424503888514d229cc0c3863b13c62164230426198ea252c5da8b99132a24b42a183dd187a13e4272823084a3180c576423194da0d343468aec818b09841288564814309cc1c580c515ee028423e837f0462204c311423198e212dc2898c6d01ca10e403682ad09e202fc1f78b5103962dea050c2730716031411888ab172233bc2df8c7501420e6c636423198e2146c2de839d04e622ac63888130c560a141c5832104610a1663885bd0a3631d42318284873b2e44615880112250dfe1398c7515ee20da118cc5d046231b218dc3c51a650c5e5db8b8285df22a41cd42c5976a31b4156843900da1efa050c2ad0732028418b81b5031e140c29c4231883e146c1c5823119da102c092844305de24ac3674231919201d43bd823112562eb2161cd21189d0a1663a8bb51a5503161398b9315ee031412e896b154e25a42c240c584e62bdc25f85dd172622a43b881a10716031467687771726097457b88a907360dfc4bc8c6d14fa19d418b8786818b09cc57b84bf11422ecc57b8b93071622a43b881a1018a084c3068c1b050a0f744ad891706fe0e146108a7d0cea0c6c5a9884f058a18f44318787073a03ac16140c59836)) (q (ReplayFast.packedGroup 6 0xac5848c730b1a1acc0b4414398e623244138a84819b0a0c8018c75028a03340fe817f0afa00ac36e908f1f9241fc70c85531dd6002c073860b17322b046398f2b0d66001c45787810c8a14f403d80c9216206a46b1842b04ba410433c873d0e1631c411c8c2b0286233c47482771c5a34f441782791d660754267831b0c721224499889f1de6199c125864107ee1a44056847f04e90a0e0158c730d6622bc21586b3115e182c5f98569145a28fc38487030a39033663a802b18e61acc00380cc84eb406483f86a70745092e77586a9098e1b241c4424395822a5c54e86590bf222f440241458e3a31e413a8213158215f40a2802b0b7631cc35980cd02fe090c13c860b14a1090e7e48fb304ea0c2438e8c79028a00ac79585bb19da31cc35980cd04963c047758e190aa631d400584810c863acc1d98ef31e12131c07382391a7a24cc6208455081a410485886a720321ebc121900318e61acc56088af0a7a19142158703145a28fc384851c84970f7463986b30426092c2f188b31ace1b4462a8425047e091414740cd98e60334064427598e200ac63986b300f5090e847907f15c61a9c15442238d662c245608c3314060f7439685c5045a13bc67581d9105e20c432a8c2b0c022504111420d8d6622f4349842b0caa180421287070ad1071e13a8292828b05140158c730d6604720b4c60b115e236c01487a8828b38642a98eeb00163ecc015820d18f231d4639824302023cac240823520822b0485881fd02fe1acc2be908f1f92039c30588af17322d740a1853d0c8a01ec0d4825d085619e463882391a52233c38588e904ee09e469e853b1d66071c4408821203231041d9849d028a36cc0b486410a1a3eec1c3425f955e361a121c02b18e61acc63a8007019a28c211ac6b50c7d08360158c331582280c63986b316121cb41ee81d9046a00ac6398c751866280c584824302020832121cb9905c508d62f084ef19d620bc418865518561804094894102fe088e4a286f9080215a2094c8af0d6636e4094420d8d662e6446d822b12b21954064413d9dd634943da802701c2190208cc2990a2e10642bb411792a61642045c025004600642c782d70116060453a40f99f92109c47e8118812b208456a8283052501ee45785d2806b31e407680ef1a461942015c71d18f231b463a802b006a025402582df02ea01ea04ac71d18f231b463a802b0642045c2dd8ced18e610e403680950e3a31e408b85bb18e622bc3e180cc812b1084457860b17321e0401c825d0816256404a40cd915e16ac560860b173208ec01c81d0812b0d2c2a48d52806b31c463a802b06421c7463c811719da31cc636843900da22bc2e986b90d6e0c6427b8c7517320d2c32482a4805700d40bf83010e3a31e408b85bb19da31cc63a8c6d087215f4036860b1732097419b802b055a084c04a8c7904260ab45cc825d12b2182c457817f0afa0ebc07680ef15d615940d481431aa6090c0794095881604cc1628ac91a521b4435b82ff0bc500ae2dd8b9904ba254c4ac83370c1622bc6768c7518da10e40368c71187a12dc2e98aaf0d6e0ebc18c89d30e5210f44248d5309ee117c564878b0346060c29d80f305d60a94480802b0446016419f81eb04be07246b98919012900d6180871d18f2045c2dd8ced18e631d4636843900da16ac457860b1732036412e833712b2254c09e82ad019a003c00880ef076e2b240b086b713a6354c540853b054a240401a81890405033638e8c79027a084c63682ad022e16ec6398b9904ba254c4ac8337115e03642d581810c160c0467685b70b6231d421c857d00da033463c85bb173209744a98959115e0ebc3e1854117e5033620585f3134204cc56480f915d615942cb8263048e294411a86b713a603346a98a81190614ec10681e88407080c0f441619796032209ecfc91f661c7463c81171e5638642a98eeb01ce38bc74f812104b234f4620800b090224cc2dd8c73173209744a98959066e3bcc30588af060241048588ced18ea31b421c806d211e41fc6388eff187a12dc2e98aaf1e123acc35b83af0632274c394843d1aa62b24316818308be14ec175890104460384242881120320f940b08455027a0eac4c5900e86031c7463c81170b761e0217fc24714a1045e38e811718e631b463a8321115e10e4036860b17320bfc5cc860b115e12c41ac80070352074217fc00703521e0412e84071a520d2c2a441d19856097208bcc75022e0cdc19989031aaa216a08bc60b18e622bc63a8c6d08721c7463c806d022e04045cc878104ba0f740d489591a5230ac29d8bb706b212c420182c5074e0e942738c710cd22abc5fe843d03a207aa08bc60b18e622bc63a8c6d08721c7463c806d022e3a7c7d98c73115e31b463a83af1e5603b4077832320821a9c00390b10fe2174c7808310822f2b042078007035213cc5cc84470b56100c626840704ba0e946948c2b0a7608ec5d582a51202212417f80f700b2196c1808673072a10bc12f842d022e0e4a258cc79075e03b407787f109ce1942207c8af09e6161a191c8af09e50c4638e8815203238642a98eeb001612040738e2f0242096469e893320060fdc7e48c411de61c748478c7520fe3c2425f8323213e42845b284b11f763f448478fc918ea41fc1918311213e428469284dd081d0e8e3a28c810745) (ReplayFast.packedGroup 6 0xb4c35c8430806710d41ec402d8caa00b2015cbf7001100761fa8d0480130024015801d18e6170463886b300f50026015801d18f2115c0048c7518e631b42be80550a6a22bc2e08321010e10e46388bab00f60ebc06684bd095210f200ec02b001200740198a0300ee31c4038822d18e600cc03b8a03017231d4638804500fa0d7c01d891a80fb31d429a808d18e206cc0ca807d0b2616ca03ec51902fe022c6bd831480e300ac00e8c7518e60024019807718e2049435983210a3205fc0388215042201f40a28c7506ba01fc619844880fb31d429a836d0b960be43ae407198ea0024190802b003a00cc03b8c71036617ec03881950a6a01f2046c06306ee0d92045c02509920b9406d831c80ff31d4190853506c611640358843091901f60128c7300ee280c0bf803b01720534619831503ce175403781d9084a0f4a03bc1d518e5011663a83210a3205fc2be8457083a104c2f5814318e2023410981c700e210cc21b84c4806731d41908c730a3205fc29a8c6d00da021c025801708720a9406c8a03006611341988c71186e0bbc4138449008a123403f88d9068622f403e840b0d7a1d4a00ecc7318ea001c0a680090d563f2470c85531dd6039c74f83fd1e560c7c3d590b104b234f44578ef3005619fc83f86a700ee1b7401d857f0d660eb47598c711e0200a408e82b906123c2435080b5098e4104716869106ea36cc62c898b1f7a0da400e8c7318ea001c35988af0b922fac0b4401d803a0c247758e191d3e0ff47798f09098e0dd462c898b1f9240348079003191e2b045cc808b133e0e2200ecd13163e007480c902080ef280c6398009005631b417d807718ea31b421c8017010e15f422b8055019a13c43748177011901de03b8c71045a02d6638819518ea0c8429a806d08720a945e18087030e093c0c68315109a127c2cc85a3017605f402a858b03fd01de639807b13a226aa038c019003e17ea004c0710056002463c807718ea17040808c730166256420840b398e20f7412f891280e331d4636806d0056002463c807708e2115c63985350b82040400b843903361ba463885bd016602d40db866909ce348c2fa85b100e20ae4542882318561042038cc6d02fe15f409983eb00e2054c0a888e9038a1e2205ac077016631cc004802b18ea31e422b85c118e216f42388c6d002e1ba429a819b020215f423d800d04320e9c2b985650bea16c405a8d0901da208c21287e317323622076c0090056170463883dd1a6d02d60fc8c7500da14d433281ed055612ec2508bab06ca32e45cc833703e102ce6398009005631d463c845700ee170463885bd08e231b400b86e90a6a10e4036817f0afa2b0405a83050166124c65c8919039217046388c7518e614d40fa8d0910460d4205acc6d0872117c46c82b9042a2a12059c30501da0cfa03bc02b00122b043058b99022e1704638807718e616ac45786b30252191446486cd12b2150203bc009005631cc63a88af0b8231c43058b990f76045c29a8c6d00da10e403d86b9075e023c5578d37120610f442485cb1202117c0c586d6801300ac004807718e61acc63a8535016a008403181f902e605546388195028a06440db81bf08ae0a040f483550056002463a853502fe31cc03b80b500c607e40aa8c71032206e4359814514062b042be8457036a04bc3588959041a246c474846f05721f5433c80b317d6291c5be8b9b091506d60158c75001231cc03b80b500c6055463886b3036a246c3ea882f023d07a62d885b7103e000417c820d06ca0abc62a41bf805600240bf8c7300ee05541118c70836b31cc35989630a3e24ac222419198e61acc0df82b9115e10aa0aac1d518e502d6015800900ee31cc63a817f016a31c40d9808d0445051610a83cb0d32246a092c1b5024902d60ea8c72811b31c40ca85350afa115c109859f028a09e42ea808c80ef00ac004815518ea14d46398c6d00da07e40b98439002e05fc50180d9016a06dc334844d05f631c409983eb0162209c1778c3700e201dc02c8ba5089208bc1b281c5054d02d663a8c6d002e14d405a4155805605540044173836a092a0aacc7518e631b421c801700da05fc29a8a0301b205540db8669036a113417d8c7108be04cc41382ef186e0c1403880770892124c0e2822e82ab31d429a8c7318da01b400b80d9140600cc17d8c7518da10e4036817f0a6a117c099830505fa0ec448088d7065e135c638882705de112424740ed876232e2019c01308b600ca06cc6e901da116c019c2fb02e500266398ac10c1622bc0d484471732045c00486b300521292004cc73115e182c63a800717321eec1c6853518da01b417d8017087203641f5818b0012051c019819102a9062e0c582028013073c004833f09fe182c43641d59192121a0dfc1eb03e602c44374155973222bc63a806318da10e4374815500b2172c199832f120608ac6388b17092106461ac8191037e06d4115838d13a6316c0f440b580c631b437482fb08f607ac05a81d48497064409281d503d90366636801718ea01b429a83af01da1ba41ac819108b605cc1c688af173201ec06481e901b208ac3bc814d1b1219542658807064a0fec2124173832219a40b981e703ab02c46384145860a130c19f400998ea073c00440cd98ea31b4036829d039e11da004c009067d00ae0668c7918ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1460188499005700240188c7318e20144015806718da31cc0868008805731d45c889171b52252c56085bd0e1e0ce458189091ad600ac1d48a030e09019e004803518e600c4638805100ce31c411483a508e22e4403b8cbd0452183c1d384e711ae19a45fe40778b7a1ba403684391582245c19b8955185621ec6268b03036e2ff46b5860f12da35ca033c8270e01014603380310c3e00245c88921001200c430f806700a200d40048c730062019c638807718da254c4ac8d3880ef187c2388399002e1ba42d0805080cf31c463980310c3e209c1cc8009172200d42b68c3f00ee31d44a58067006a31cc0188077037214a4238861f001231d41b8825b073215b42ca859b187e04e463888270b022e4403e833b0f1e1ba4051864d0e5e32dc05f82fb03f607bc3138197024e1dcc204887910fa2b241da407d806a00c4577406798da0154359868f15ba019c4648269111a1c5c37383b480ef11a41cc856d0b2a166c09c861f0b02149c19980770c3e02c4638407788e206e403b807d06e2321c03f84a7017901f619984390906005c45684bb1b4203dc05a4077837203f461f8c71104e31b4515813b04ce23241348077053601fc04381f7050e082c5aa8cb704a605e405486a4805729f40154031806200240498c74806731d45da8af7196900c601886a71582400c0898fb31c32154c775800b01ce03b411c844f18e20c24780800918e600d401990b119de3f240fe8f2b1a7a155c62083f700fa002457b8b91062d01f675983b31de63c2426384bf1f761ec47e8807d1722255412e407da0821ab480680f91a4a319c01383e304420cd431c8e2f0c1615f40bf86b314a100ce01a81008063044c7d98e190aa63bac00580e701da08e42278c7106123c0400480350b02170c2ce8597203207f47958d3d0aae00c4636807d0dba3c242638fbb0ab21fdc0198035020100ce8588cef1f9200cc759849d0116190407c8387061a2194820817f02320b5c04a864f201e1ab4353403395ee2e4418b403181da00d4638811310a6002415680f5006210e42e185970b3a368c4298581066614b406d80d70a2a2ebc01940318062219407740318a72235c01880910a0503be1cc843901ea161c07783c6822731cc0048ac107ba1f846ba40d780da0ab421c8333037214b409c819f123a14540c98cb70152035c36287c481db002463980ec821b04344ac80b2821b2e4465e8601016503b663585b881b7214c49b8586817b0aac34a4033837211cc23a8139073203d411986e9055a0b34019806503f6142c05e40d996ae32aa066ca030edd02d6296806d0e4a0adc0f7401d9c5e31b47758e19090a1aa400e84c6810f07e403181ec80ff0ccc21d82c9057d01f663686dd1c5a3864779831a806b002463985ab0ece16e2015c6731489002603e8c79006a31cc457821318e2085405a807d18f200d4639802b001222bc1098c71042a021c2dd85550ea61ae435b80cd09ee31e42be8797187a01fa066c4f71af21e0a043c03518e622bc10a87f10bb21ae435b84f7010d02d63598754810f01f401580b5001231e4043828d0171021e03e8c79006a084c6388c73005631b405a85bd0012115c10c8217064e321c1de8457042631c410c8217042a15f425184bd0bd6021c31881810356348c5e08775068e2e6c19c88bb092902d603e8c79006a31cc01580090432085c19388af042631c44968c3d176a1fc435c86b709ee318c6bc8001013a1e0c48c8112806b01f401a80cd016a31cc03d86b90d6e13da066c5c118e102d603e8c79006a115c2be802b0012159461f80b50b7631cc2de879700fd02d6004802b00fa00d463c857d08ae159461f8229051a31cc2de879700ff1e0c411807e806b01f463c80350b7600245da85cc806b01f463c857d001202d41458035161e13dc06d8564806b31cc05a808100fa002463c803507521cb435980d905ba30a406680ed0d962512076c8af0c1615a206dc68b022103660a4885e806b01f463c803518e231cc05a872d00122b74040828b125a2ed42be8567163200ec3e88bbd0e9a04440a4868511f20d0426f824d019a2d7c1878b5b00122b744a2876302de06ba066cb970c3902d603e8c79005631cc01a8c7118da0334195844700fa31e42be80d9161e159461f803518e231b401580cd001231cc23e892d176a173458783a5074e0ea41948c1516f2069c15d81ab1016023407780b481b300245da89f0819b01f463c8009176a15f458c89f081732e64086403580fa31e46398009006a16ec03d86b90d6e13dc6bc8782806b01f40158c73001231844578c6d006a2c2c58689d30ba500d663c80350b7a30f449683a5074e08c41d488af176a1bd46568d790292065c3c1846308ba30540468cd9101612c40d580b5869e101a01acbb518f215f42b18b19006a117465f408d888610e4102403598f215f42b18465006a16f461e892d176a31e42b18b190bbe2d343ac8149088610e42318353110a067431b408b9c3238b424e8660810f0d5c1a78c5e81031acc4578cd480ff2ed43c1878b01020a2203ecbf7001101de4938c7080ab1acc02a40718e6e114a02ac8c902c501164178752807716ec22e8c8c803b007431c402b801200ac5da85cc80570024015803b18f21174284894b09162b04582403b95820024639860b115e00e44a584471732) (ReplayFast.packedGroup 6 0x332058d0411882365c3a28b1f0956344405885c1211d01461b7808308d6098404585af0b82423a00ec01d18f231cc30640319722074200ecc731156007401886b90ba500c6639801d044e31b42de84f700620ebc2978aed09be24ac06d843900da31cc1138c6d187a204c45580510e521b2c465818314da29ec53b888b09e9036e639801d0b7a14bc27b878318e900c663988ab0ba600766398a2318e231cc06d814b01da1acc1d7803102960072076c0db02ae1f6a06dc3dd18e6274c60340d788861082066c4ab0161031e63a869f00f902be7e38c751a2a02ba05cc4bd014502a605c8c7480ff12e403f8ae30f8e1a9c05440b18162031a065c54f0385031e83f8092818723f43a28b1f016a10a44eb834d2042020c686846b07c6098426d808a81270e6c1a68083012604b205ecfc706d502d683f80b387360d34041846b0127098404580930cfe423c47740af8d3e12e2048d0a50121021e0438d970e8a2c7c2558d151a1a40844eb85af0f96020c057846a816316bc3e58083025a02be130812b011502a63a28083163e04b4214808b04c1028e00880151a9d025616c8198812742ac1fc4091a15612ca047d0a904e5022e85483f8810f3ef42ac4083a1620a1203fcdb3061901f66d987ae80f7157c3d740778d4615c2039c6a3201d01c6692900e805b00b463c4069955e094201dc03b18f1019e61982dc80b3032c004405580aa31b2028c1bd18e5011618f838a80732b6c22040338f0a30f45ab8bb515ee24e2005c0390016084c639803318e216f451183dd15d900e663c8a03006631cc455800b042a13844e886fe806731cc0048033001600e410a821318e231ac2608270806701140198008808b31cc003403998f21c7201ac7670b5500ae63c8c3315f2302450183a08017002c38e8c78802f01c4636400b802e002c63988ab0e81005e00b8c75005616ec5da86568057005c63a894b001631cc03a8017005601cc01c800b18e6005c01a802a807331d44968a23158219dc4558bb50ec20f743a785db09be047c61089d30072219c4c18a59149900d663a807500e62b0433b845d11562ed43a784f905ba1fe46b580af13061bc2015c01718ea2ed432b4017801631cc51188ab158200d4005801718e600ac08040358c1600e430584d11732045c19c403189a2047a015c8ab07ba288c61085c900561adc3a9402b935a00766368d5307b6072a00bc01718e6001a00bcc71001631cc45585d318e231cc2de800b075e005c0058c710ed231b4036843918e616f44098a23115630f41ee89131aa60944061853b030621042f340179732023c2688b991121002e0158009001631d42dd8cee80174064639804518da01b4717803503fa00c43538ac10012245c8018b91005638642a98eeb0016039c7d98af70b6e16c42dd843900b201ec79590b11f92120400b908f02560c5c1ee8d751d660ecc77982591a7a155c62083f70f5e019c4aa904100a20ab400e8c6d055a0cdc1ee8b9100b210e4376806d1582245c2de8913187a2abc2d6878b150a2f0429d8bb317520b1407988bf03020c1c1d7824509ea2d1c4598237163a332a00ecf011e12007425f8fbb0e8a3f4458f84ab0f8e0a140968261095e42a42d789d70afa05fc8108083201a349409e83350c7101460048b9107ba0164636843918e216f44898c3d155e16b43c58bc10a760c1c02840678056002457b8b910b762df2028cb21168d005e5c88917158201ec636843900da11c400b82b100ce172c6388193055a1dfa00bcc6d1722245c560807b002e1ba429a8059087201b41bd8c7100d20cdc4a985cb12022abc028406997222df2022c0310d4e2b04004891720062e440158e190aa63bac00580e7006a3ecc36e82350b6e16c42dd8c731e56410485886b309022bdc02c807b1f9201f4759807f006200ac01a8009172216ec6398af700b201a4043895300ee31c402285c0810f00ac0048b910b762bdc5be407f8766423c7798259025602cc1ee8d3d061201dc6ba855718823c041fb8f090f5e12fc26387451f762c7c7e884ab0f8e0a140968261095e42a42d789d70afa05fc81081c7201a03e4692808b04862b542cb826e80fb31cc35988cf126a10aa03dc795170901de69c8c7280d32e44639805906f631c40638d3880b325645be4031805616ec0188c7519de0022018c00915ee00ac2dd8ced0b0200245c8803519de00c4181806918da10e4156806d16fa0cdc5c1864901e60b144808bab054a06240c786e9067e034402c813504c616242d44069805600245c885bb18e62df44ac80c70e5a31cc3768ac10d66182c45786c317e620ac0b08a43070900c60158009172216ec639831718e200d40188c7318e21acc03d403198da01b4034895312b22abc324803080d300245c88b7c80cf31cc17a8d09018e3502028ca850572073c0f385f107d500c663988af00d209c2015c05100ce31d40048c7300621c3c5c88917158219c40158da90b3e14ac06686550da61bac3a94067806200ac2cf8009006a31cc028852b1582245c57f8141019a3024501866b149e29ec022837b00ce254c4ac8c2b0caa2e9c20a8a85186224fc460860707be35ca033c2b117220bd447a84cd11a206ec4b84045819a19e463686b3008a254c4ac86550d2623a2022cc6d0d6603343358b91197a18043758045023d)) (q (ReplayFast.packedGroup 6 0x1b8409bc9df10d1003600480d5001904b683f8fb30d3e23f468680ed011e0f04329412784b20c7c1c0404190be0102042cd9b0109022e63983a5026605aa041c7c70106022c093812c826b085c2734133875225fa097ceb300160822094ceb300163bac1ff412781aa098201cc0d50071005e06a8016824b035401c411f81aa31e2047c0d5011d00ee06a803a8187035406140cd81aa0332043c0d5010d020e06a80828127035404940b581aa02d2058c0d5016104764728c788233035426a40c581aa031208bc0d509f9044e06a86d8821b03542fa410b81aa1942081c0d51b05040606a85c081fb035442940f981aa20a207bc0d5181d03ce06a8c8c81bf03541de40db81aa1592046ca1118f100ce4188c78801b24b463c85bb01b60ca420f802918c22fa40068c6d01ca20cc20383a9187a2ed44968049059a139c1ac8463011a00cc2be8507051a05dc5948492802f005c63c40538792039c11c825906c20f5a01ccc7901be31d449685bb01b6014c5cc83a5075200a40068bb50bb601bc3f68c75125a16ec639894b110a263c4f189e100ce069c539820518e229ec082803917ad037e63c85bb18ea00a40068329083e1014075865080a731e463a850f03722ed414b80530b7600a400680db125a176c03787ed059a0a8c36c84e703c6203a06dcadd06ce037a06ac0db0b1102962e78297042615f406a801b02ea197c57580a481db40643538d0281c7110c569869a81bb0e9c2e340db80aa2fdc63a407980f217ca009c2570d7d0036002800d002603a427440d9915e2022014c0290205035e63687a313b210d42f94057841e015a042c8fd004d00a635e8c72804b03ac01440238032008c0128084800b16ec00240b98a1205fc06e88dc814b0cc446b82da813b24bc0988a7c81030b9c1ce83be8083139463688991a76110c02040799202138a013ceeb004d01d653b8ad10a39017620f8add15262dd2013cd0d004e032a02dcc71187a14cc23c4055800e31ca020c0bf0d0e01044d7404b98e20c247808eeb05b2039c11c804a8017002c03a404380860df4148404b8242114201bc2e7077d00c61fa86c9118900a619e81c100b5006e2be80e2801301d4004400b806e31ca002c00518e6017403a8009003a00a40528c75000d001600e800500160a3403a8009003a0014234800b06520bc45c98c73115e2bdc1de8c3f0b3e31c44b98c6b000e1d442de8c7501b624b42318bb50e1e00e40198c6d13a60ce464385ff0d8e05ec564821b0ad21bbc28082c7169e0ee403a8009122a0c4c4f589b112ce15846428857073d005e22e86d8800b01d40048c73002e001402e8030802f00740038c74800b31cc00285bd187a01d40048af7125a2ed43878d79056600e463189d302162294339809c800b005c639801d18e20154002801d0016012c3938080800b0b0403a80090e1e31cc4578b93003601d40048055002e31c403c801d15ee2ed45c983cd125a0e9c1d283a900160ca40028165071e019c15d88d30dd2035a04ec075001222bc5c985ff0ea204dc37d408187e6139a00dc1a519d20682002cc71055a01d41098009003a00143fa834100361d343db84751a89015602a8c70800b01d4638821300121fd41a0800501ed005e639807500120074636801713d220bc418800701b5005e639801d002e001c63a4017976a31b456e892d00ea002457b8c73003a020400b83a900ce234a00bcc73002e31c402ac01d007715f401d401798da2b743598075001230f42de8017079e015431087fb01b217944da891480f3002c00e85a700ea16041cc8009191a11cc23a841709f501d60768c7301fa017400e807900ea11a4005828d065a0ef405c85f480f300742dd8c7318f230cc49d407581da03f463986b90d6e017400e80f318ea24b403a84f7176a01e4221875716e2118c2be8d7918e2043401d4079803a117407c800b020203f41d7832901e631d403c8407182a0e941d3880b12320d3c04e821d035504361ac88ab0202007400583a5074e0cac0d5860f0789040607e8c6d0d6631ca07ecc730cee22ac5f940f981e631d423e8c7281ef2d2c3a6826c81e731cc079408f8852023a079c01d000d01de68a8076812302b46328d9680ef12e44a3807680f701f44c9807a811f023c477809101e503d621f9019204103ce130812c8197345406589471a19030e83f855b1096030a078c9231c59037e2218ad30595030e571907f015a030a053c0a70786037a077c61119cd037e0ad80de81db31e45848c2f04c9006e00d81aa814b2ed43f7814d08c5009e0138167014a13aa064c4c712fa00aa018cb93068a0322015c95f01d9007600e8009005631cc63585bd006103b64538605084d036e63a83d10e1e0ce2052c02707c632c2015c0a5003a002401540a5803a00246398cef18ea03bc0368ac115ee002c21c832107ba03d4005801d001233bc0778c7118ea107406d8321087205c403682ad04262e4457b88a10afa05fc32480f3038e145448082a503120ddc1b980a501da182407884d881eb00d422388af0c16274c0d281a9133e17b448a853b06f103be6368c73158200740048af7115e236c30588a1095a020429e86cb035230ac5d987f50e721cec3b38561070903b61bb8c71055a133c426826f032e30fc5a340db98e20ab463a82130b3e061c0c640cd963e) (ReplayFast.packedGroup 6 0x38b403e80871f66025474f8f01004a0212025c07d010e03b474f802500960c2c06640599e560014094800b1dd63acc04a82591a7a007462e8fb31f9231040728bd920061a9c18f85572032212c1d3904106b2243c46b8e9f18a2366c02c821318e23bfc635887720fe0324571806680b3002c2be8a5300390116353901900163f2462084bf0e8a155c4258b1f095623f42be801d20fe0164022811b1dfd019e47e804480bb0014094800b047204bc7958d3d0912007403e8e9f07920464847857d0236084c353901920823bac759875f0ece0eec2728dab20fe09e40248c811022089434288fb0a3a009402e8066810f002c4c288c91782247c13e83ba80a31a9c80c800500163bac79581291d66007463a807d1d3e0f245f288fb024e212c12c8d3d063e0fc40af8fc90232423c2be811b20823c040128877015a1a443a28b1f095601447d98c5d1c5a366c320808680a31a9c7e480ad0e8a2c7c63a88fd00b2005409580d500a1021e68a808720fe0112044c4e7021501f6005801b0b9e040a037c6c30711019683f9041000a002c7758f2b02523acc04a831f04b234f449986a72032212c571857d1f9200746388f01004a0464079811b0cbe21dc348908f09ce016474f80571f66366c13c86ab008a01240328d1480cf3ecc06140658402190202cd07f0d4e24cc4258ae31f92310463a88fd0122030c3a2815f163e005405a4053803a03f40298b0f0151014e07e8bd908ce108a024cf2b0792039c11c8d3d208200744258ae3010610a458f87451b2e02b462080251f6603c40904005800a00f463a400598e6012400286d480931b544678b0d16162eb4457842a800f0574044400590fe31b4036800518e20ab408e800b0afa2c3c109801d066e001c07284390a6e036c1f5824700250016002868318e500160028bb7173234a412e404798da10e40eb82c2800b002c2be868d140a30f41aa804718ea1e3400e8c73118e2094325886b042609f402b88d7000a31b4072843900da0ab41f5800700270074161810701fe1afa002c6c1000a004a023c94b027631ca022c6a7203212fc013874501da03d405940398e8a00e2020c3dd155e256412e403d976a195a01cc0ed019900c656086ba805301f4353402598e23c042eb40178692366a00acdab0d4e0b3a006c68918d900264a88c6c800f11f43c08c75000d001645e82bc800300c434f800500524104795800b18e616ec496857d016e11740338001002e03e406d83a7026630541d29003000e002463985bb0002005c1d283a7006200546308c6d001a0d6441181ab0c2200e2006cc73002a244a004cc711e020c240d380f70196167401280eb067a423c5cc8bb50a42002449682ad00ca00340d8400998da38b456e8131056a23c453c806f0c360d0401e8653030a184402390190d4e3f1c7d98eeb05ee12043d5884b1d3e014c69e84ed0e8a2c7c25a812110ee131c3e387bd0eda0022006c92d056a1c6c0884009a0fe3ecc47e812d1a1a056407684db011d000641a80011732001410b8219042631c400a8031042a31cc6308c6d09ce1cd41d281ab0c2204cc01c8049125a150c4a58ce502723acc4578f2b151a00242e48e2e801300240149041000e3f1c22e839920064064005857d1dd63a7c1e480e70d4e41fc09980951b36096469e804510962b8c61e892d0a86003460a83a70012022c099828d08da14a427381ab173201941e08611087a025c0828040801b423c00684ed0e8a2c7c214834d025a00ac06480d310062f9443b8041018a3bfa01ccb99125a04cc2a1894b026e052c27b81a30141000610c80050052085c1098c710b7620d46308c6d01ca31cc0038031042a24b400a80e3190e2fa41a98ac3007200142dd821318e220d449680e306a62fa463980070062085400a800100b20ce201cc2ed06622ed45cc80390672016627b8bb50782112c44d4049925a00c400a85bb000a245c16a8c61067231b45f480e50886038c06383a5110606aa01dc00501d2026201cc9290b4a03bc2ed4031800a00a4639803118da001c092821318c231c2018c5bb000a01244198c5d026a00e200ac031129a050c6368347005216ec22e8603174600ec00a83a5122e051201dc10d1a4630542738cd915ee2662018c00b028631b402a8fc708ba41fc4a68eeb1c5e0b64073800501ca0d1c01490411e5616ec018845d001615f41a38005052e06e4284801b02fe02e442881db12322e643018145026a01646db40319d3e2e64301812104b2011469e803117323f1c22e907f000a00a48208f2b0b76002c7758399074e04cc60a8135074a139c8019019024a069c66c899908da0f0443484ed125a1a9c033884b18e23bfc8478b3113be1d142a18ae310ee297c58f87c7098e04b2018c833015e005c01d80df043220d46388eff028a141447f88770782406448c8d352006110c49686a71096087c01884ed06a62b8c3f984c70e8a194c3e38b1f025905162dd8005106602bc4cd878f1592321a0a1c90b18e50296002800b014902ce06a80b2818f2ab4447407f81aa01fa03cc07918d901ee03d80c6807300e400240dd81ba0012051c3a50145032e10980d50db502be23380d50fb101de03b80ae817b032c05e414185420016002801c827b0ea44bf413b8276126c69b413b977e2c2c5bd41398c960ce42fb862502da))) (q (q (ReplayFast.packedGroup 6 0x41045b98c2b12b2350c19b800b1dd604bc0948eb30afa4064353801f00b6084c0808087211e3c0411c8d3d091224cc016800b1296084c63a8d43066e007421c82a503260eec06c402d9c5a02546cd8877004a1a4403d801b081610cc0139003015603640c0823b053e359200fc94b18ea007400a806b01d60024694853b066e002c6368019003d009e094800b047234f47758eb31c5a025401286911e0221dc74f8d9b04261a9c80c801d097e1d1406680ed017a009c32088fd029e255c5ea88af0f71006e35390191e56007420f841b1f66400c47e84bf004e00e200cc43900cd005600480031a5230ac4ac804b00b6255479580050252002c7758eb3066e252c5b985b70b6200b47168095024e084c676853b06b23f2463a9041003a15f408d8087002a1a9c4a58fc9000a002c77589551e5604a475983371a862dcc2db85b1005a38b404a812704b234f400e82130afa021c0128691203201ec08d8ced0a760d6463a9041017e00d422183ed08660f5401b8f2b000a3acc04a800b1dd600745b982130afa021c012811b0252096469e86a72032410461f8b3701b64284575801b013e026c74f88211b3600647628ec7029e03841038081179e2f5480186bf016222f44ab87b8806f29ac59c90a1006e24bc79580051d6602540058eeb003a084c2be8087004a046c09482591a7a0d6419b8fb312ae1aac05183310036027c04d8e9f099e366c3e6803b048e0eec38c86be80770074109857d010e0064762814f03ca078465d4037806e002c2be8213003a091c06083bb02fe036201bc0db15d6006c04f809b1d3e20846cd80b10032400c0708461006d00d6353894b1f92002c77589551e5604a47598e2d012a049c12c8d3d0d22406403d857d042631d419b801d006a09e413d824704fe036c232883f102e0e5c20f8040806b002c2be82131a86007406083bb02fe036200ac03b06622bac16d80db0b2e00d43538fc9000a002c7758f2b02523acc04a812704b234f40128691203201ec080908f0afa007408d821318ea427c850812b09a62d9c5b2877d002a400c055841b05c21e8c1df83c3086603ec38940159d6602540058eeb004a04a412c8d3d0d4e40640568745019a03b400a80bd11fa19047d98d9b05be3a7a01ac045006a09344578d64806b0014005857d0426036c2cb8c3f003a1a9c79581291dd63acc716809504b234f404380250d22406403d8101211e4104021892f019e2334028801d001615f4080908f0426021c05586e5006a08940a780e10442029c3d14035800a3acc74f8d9b1e5604a40058eeb012a096469e80250d2240643208d1500fe00d483f4051a00602b405887451f662c7c2558083085241fc5ac84970069012e4aa8003001216c42db8d290a76252c63a833700160074636806d01ca10e4152801f0426064c00985f2808b2a5c54e88ed193e1e8a021c0a30fae010200cc00b003a006c080908f042615f404386a720323cac7758641003234543a28b1f019a12ac076808300e210a4327907f12ae1d9c45787b88083400c7d980b0805b001400582130a760d6463a801d00da039421c8bab01ba0ab448082a50662064c0688013027e02ec2be811b01b60cfc131805e803f252c63a8955001200746368c5d1f663f2479580050252002c7758eb31c5e025412c8d3d1882049c0018ced0a9a400c80c86a7109616c42db806d1a5214ec19b8439054a010c48082c301ca41045b98c2b12b2350c6388eff008201a4635844b10ee060483f84bf098e2b8c3a288fd163e024c07680151a1a007c7ef8383021e045412040198d22002c1098f2b1dd602b403b90030c821604043400992b200b2001c94b18ea25546158959023e012c001908f023231c402d806918da38bc0c08058800725544a58c75003a00146158359023e012c27385cf1d3e01ac1d2883f1a520e648018f2b066e01444a58c7512aa41046948959000a002c77581291d66007408f8f2b20321a9c0048337129631d408f801f0032000c694853b18560d645b989591a8604f41d38045211e185c08c8b3f18e2016c2a18041089631b41a084e50872042403040459a522dcc08f83992006252c63a8955003a00140058eeb1e5604a4759822518560d6427385cf1d3e0f2447d8127074a20fc09e857d00063f244ac8d43008a016c109808700ba0362022c11f1e560014094800b1dd63acc1128c75003a0d6427385cf1d3e0f2447d82591a7a0c7c8208c6d1c5e0fbc62e8d9b18e23ecc4af802b18d60112028c53b2082002c77581291d6602144aa894b18ea00740028c2b06b2047c02584e70b9e0e9441f8d2916e60e64801813d1e5615f47e489591a8604bc094805b0426021c11c80511a7a1224499805d01b102166368e2f18ba10e404a8d9b1f66240412c831f196234f40338c711dfe31ac43b84c70089019e2be811b00f1012e4a58c7512aa007435390191e5641046948959000a002c77581291d6600264438c6d1c5a016c04a8119024e423c6aa801d0096400c46d8955110e014c0048bd88097212c00e804b0426019c4ac888700b631b2033cd5511b5012e0028eb3003a355446d88871c5a02544aa800b015e044c23283370f4a3ecc6368c2b0afa3bac79586af00963cac002800b02261194057857d176a3f246aa8eeb1d66007419b89551856221c35787a518da) (ReplayFast.packedGroup 5 0x14c80190190afa046c5cc825d007a31d401083371f923a7c080908f1e563bac0978129047234f41f08933003e08945f284db009241fc57b88a10aa22ecc00c80051e56014c801801f1d8e3b1440686e3131a281400e80250d1619bc03a8560804b2e6412e8337000a014c5ba900316261b8c00f401998da01b400c400d800a002c004857d003a046c00180151732097401e8c7500421e047e48c751e56048c0a5800b1dd604a4759801d001a2e640058213003a09e41dd80d8801b009c12c8d3d024e00a462086911f66009462e8aaf001900a680c8028804f3a7c1e4809511f601bc7174023955e092411f86890a6d00864b78dab115e041200bce9f1b36005c71788af0cd600b4215401380d60074075800b042631b4156843900260faa00dcf2b000a04a40058eeb1d3e0f24759837f04b234f401286911e0221dc12e83372082007403a801b0586205c221843316262f3c0138a7b007e0e448018c85147a1cfa003c003001233b42d885b7002a2e6412e8337007a3f2463a878120823a7c1e48005001604048478f2b003a15f408d821306aa3bac09781291d662bac06d8c3f0b2e406402286a7140a008c45e8c9f052a001c0018009002a2e640c080d8800f03040178279048e08f478082390a6e34f4360868b1aca0f84499842b035a00b41bf802510ee1a4403d801b000e00ac1108021009e3eca003cf2b0252002c2be821306aa2bac06d801d005e08e469e8eeb004a1a44780887719da0304123823d0a6e1a2c2db85b1032609e414a8c9f117a281408d8597008a30fc19b90410202423c00d802b044203840108063003e3ecc4ab900305d20d6c0a38511000d008e1aa8aeb17323a7c011818101b1008e005857d003a084c0118a050d4e31d42db85b10236036c2cb8045203230fc7e48101211e3cac0978129018226240178193048e08f480182390a6e34f434583e11266212c00f86e3071229bc04e826a805b3a7c6cd8e2d0e1600c2015c00b0afa0074060819315d6084c16d83310fa600ac1738081077e148c53f82f28057400c00f8ec50dc6077c17940218d4e40647958eeb003a038419f802b07de23f436084b911661d1432080cd0c9e01cc076401f8252002c11c8d3d0d4e406482083c91dd63acc00e88fb004a02b43a280cd01da02f4686864111fa366c7d98c5d1c59005600e8005001615f408d821306aa0a5c0bf8141132e315401e8c75014a173c03e802100c6013457585b701b6064c12a823d05a2079c29183e88013000c04680330b89000e0018b9904b9000e4aa894b18ea007400280150b9e3a7c03580eb00123cac0018ced0b6216dc694853b1f92)) (q (ReplayFast.packedGroup 3 0x34002800b001215f4109801d0236000c00a8b9904ba00f463a8021066e3f243c08e9f0202423c795835501ca0ebc0758c6d1c5a2bac0038525022e0224085900300ca05dc02b87d307ce007c57b82791d8a03842a881dc801f00640068003001200540058101211e00742be811b000e1e0401e8b9904ba0cdc2db85b100261b04008800f115e001475980170a4a33b42d885b70ea610ac0e981cd1186235401e8fc918ea2e643c0800b042600742d5801b0775004e63a806b003a03ac005821318da004c156843904f6011c03c852301ad006600c8aaf00461a2402b80130111006600e80150f021a9c002800b0426) (ReplayFast.packedGroup 1 0x47c000800318e50006000805518e9000e1ee8003000a16f463840058006048c1aa814b00160074004857d04261e045cc803d04ba31d419b800d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000a02000000024002000000000000020084000000420800000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000a02000000024002000000000000020084000000420800000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000a02000000024002000000000000020084000000420800000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [47, 53, 58, 86, 91, 101, 157, 170, 173, 205, 213, 215, 231, 235, 250] 0x400088000a02000000024002000000000000020084000000420800000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
