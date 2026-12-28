import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14ce92522)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c69857)) (.fork (leaf 0x18622c41803) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14f8ee)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437831) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15e6b5294)) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2d84b) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f636c6985b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e899) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15687c)) (leaf 0x1161bf)) (.fork (leaf 0x1c61cc35863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1488e0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x6a054))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646a899)) (.fork (leaf 0x15626c45883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1528f4)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762b45582b) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1656c3298)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1ba1742d84d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x63e)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(finish h)⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150e9a28c)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae15c23817) (leaf 0x7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x173ee02a0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x161ebc296)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b435865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4778e9)) (.fork (leaf 0x15629451883) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x18ff1862e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 55 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 63 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15a6ad292)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1742d84b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1548f8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619431843) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13225c4a889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45582d) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1696cb29a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x10815d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e879) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1468dc)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b847) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x13224444809) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1be2844f897) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x150870)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61d439853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14b866)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1181ed)) (.fork (leaf 0x14227448821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15787e)) (leaf 0x2023045e8b9)) (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x157ea8290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b849) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a432849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1538f6)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14d8ea)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235462895)) (.fork (leaf 0x1021f42e83d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x5702e))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x15623445883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4781f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x176ee65ca)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14c868)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc21742d84d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11718f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1662ac51883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2b9)) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ba354698c5)) (.fork (leaf 0x106a0b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c456891) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(start h 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14a8e4)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61742d853) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1558fa)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da39452865)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16bed029c)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2b81f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6789f)) (.fork (leaf 0x13625c49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c6788f)) (.fork (leaf 0xde19c2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x20220438861) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d693524)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2b847) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c63857)) (.fork (leaf 0x18624c41803) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4b88f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16fed829e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c428831) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15eeb6294)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b616c2984b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b435865) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10e1ed)) (.fork (leaf 0x1822844e891) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1887092ac)) (leaf 0x2023045f8b9)) (.fork (leaf 0x101163) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 44 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 54 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 61 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x156ea6290)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0x79072))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4781f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431843) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10f1ab) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4298)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x10616d) (leaf 0x120890))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3646a895)) (.fork (leaf 0x104a07) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1478de)) (leaf 0x1722dc53897)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23a473869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1518f2)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842f85d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1626bd296)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11018f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629451883) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2b5)) (leaf 0x1c631461883)) (.fork (leaf 0x1ca19431825) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 50 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(start h 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15b6af292)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2984b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a23346288d)) (.fork (leaf 0xd618c2582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x181efc2a8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239452865)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d432835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622b45288d) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14e86c)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b452825) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043c861) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62d459893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14fe9828c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c23817) (leaf 0x5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4781f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x172ede2a0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1616bb296)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e23c4580f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18bf102ae)) (leaf 0x2023045c8a1)) (.fork (leaf 0xea19431845) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 45 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 55 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 62 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1498e2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21e42c857) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744688b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0xde1b435863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1161e9)) (.fork (leaf 0x14227c4e891) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e6f52a6)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45588d) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x168eca29a)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10315d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de37c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128820))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1546a128e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x5d03a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a433829) (leaf 0x11b806))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x13e25c4781f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1776e75cc)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842c821) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2298)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23746689d)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2bd)) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1a432825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c456891) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15deb4294)) (leaf 0x1822e45b839)) (.fork (leaf 0x1b61742d84b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f821) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1857032aa)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x16ced229c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762dc59833) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d69328a)) (leaf 0x1e62dc59833)) (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b857)) (.fork (leaf 0x14624c41803) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x16f6d729e)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15e6b5568)) (leaf 0x1f22e45b899)) (.fork (leaf 0xb614c2581b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10f18d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1422744c821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1568fc)) (leaf 0x118a2f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x12681c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 61 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1566a5290)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21642b819) (leaf 0x72064))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x1962ac45883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a432849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c32863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1656c3584)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x10216d) (leaf 0x120810))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14785e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x87))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be2844f81f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x151872)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x161ebc576)) (leaf 0x1722d44c839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10d18f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x101147) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629451883) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2b3)) (leaf 0x1a631461883)) (.fork (leaf 0x1ca19431845) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x15aeae292)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b617c2e85b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1816fb2a8)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619431823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1696cb594)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x10915d) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c871) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f69728c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x20238460881))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0x15224444809) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1508f0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x160eba296)) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b435865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844e821) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1578fe)) (leaf 0x2023045e8a1)) (.fork (leaf 0xd219431825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 45 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x149862)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646a859)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1101e9)) (.fork (leaf 0x14227c4e899) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17def42a6)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea39471865)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1686c929a)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10215d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422744d88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x153ea028e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x5b036))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1776e72a2)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e821) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce39471863)) (.fork (leaf 0x16e2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14c8e8)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xc21742d81d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c62ac51883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2bb)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c456831) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15d6b3294)) (leaf 0x1822e45b899)) (.fork (leaf 0xba16c2581b) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x184f022aa)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe619c31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x16c6d129c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2781f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1171a5) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220438841) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14685c)) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe15c23817) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17e2844f897) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1706d929e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1151df)) (.fork (leaf 0x16a2744a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15eeb656a)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b616c2981b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43584d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10f1ed)) (.fork (leaf 0x1c22844e891) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x188f0a2ac)) (leaf 0x2023045f8a1)) (.fork (leaf 0x10a163) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 54 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1576a7290)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b849) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235464859)) (.fork (leaf 0x13a2444688b) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21e434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x153876)) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c71863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1161ab) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x165ec4586)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc21742681d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19422825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10f1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 47 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152e9e28e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5602c))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x176ee62a2)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e859) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1626bd578)) (leaf 0x10e1b9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11518f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15629c51883) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2b7)) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235469895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x104151) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622b454831) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 50 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14a864)) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2981b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x15587a)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xd619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14e8ec)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15069928c)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x85))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1736df2a0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39833) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1616bb574)) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c6786f)) (.fork (leaf 0x14e29451883) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c7112ae)) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 55 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x159eac292)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3346584d)) (.fork (leaf 0xde1b43584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x154878)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x10d197) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45588d) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x168eca592)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x10615d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744a88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x2022043f879) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x148860)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x6704e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x152874)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x164ec2582)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xba16c2681d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2bf)) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1b432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x15deb4566)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b617c2d853) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x185703604)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14f86e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437869) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 60 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66c8584325900e20140c143239112338c4474321983a08ec16241fd83fa306218fc98b131a30c218ecc1f12fe33c44be431b982a227c18a431991d62e6455f412b82563082162c2c518390c5e60d87fb177e208218acc1514aa1b5c37c430f983e062c17c88f11309061660c81850ada07ca160c37b05810c363c1818283ef2d3c0fb8c188613212417c4307930233b44c242fb95462a940c142f9931e26240c542f18c6e263c4a642ed8dfa3052171c4b505b7171c2ca42cf94220b3a169c3e707d205f2095c12b13ee0b3e50a818a85871c0460a42c186ea05f209fc13d027e062215fcc1b0b92029c14742bd991e2032159cbaf173e1672157c5c90b290aae4748b0b15810aa64d789b303050a9e1f183e102f90a8e4c18c1e825730844f9812b13ed0a7686890e0842b08547934299842a3c92148c2151e450a3610a8f20835706ac71d428b835638e2144c1ab1c6d0a1e0d58e34850b06ac71941c7838e38b2141c1c71c550a060e38e2884ff071c713427d838e38920ebc1d71c1d09ee0eb8e0c84f3075c705427783ae3822139c1d71c0d09b60058dfe84b707c46d4425383e2369a127c1f11b49092e0f88da2849307246c341db83b635da123c1db1ae9078e0f18d6883ff078c6b341c19ab207fc0e08d4a848b07fc6a3422d98261942115cc1106a1087e1ee817c843b239c58589148437063c34589bb0d01086679c8f3b042f23fc1a78c1e842b3c6c0008f1c842720bc4188833106a062c4d189a71861083e51a846508a107ce0f98c18803f04bc00f813483d335fc6c081d98d2a30820ebce03032238120e3ce211c46061e60c81870f0a306a0dfce1118e2384a0dcce3d1c7e06ce0dc8c18835738bc0ca8e3081cf1b640738c1c824f37bc6f68dc318d23712092c1251bb1002e0058de91bb2068c00581eb03e237a40938d991b5236ec00581f1039237a40938deb1ba2374c6e18dc51b6e369c1078d96834736b46338dae824f37646c78c571b21002e109812703e236ac0f58d9d03d236340ed8d7d036606ac0df81c703ae068c00590df21ba3432005c00b1a35068e0d18d2883af075c69941c7838e35020dfc1bf1aa106ae0d58d60836707646b7412783e207ac0e481db03c636fc6e08dad1b5e36a46cc8d9b1b1e36246bb8d69024e07040d98d491a96351469c807d1a6d049e6ac81271aa5084e0f881eb039237546eb8dc31b8a082c6dd8da91b36083e6c38d7f18a23602105cdc51b8636b46308dae83ff07fc69a818d1a6d07fe0d98d3883e3367c0c98da083d707240f48d8a839307ac0f881c9038206cc6ad8d5d1aaa35246a58d451a7201ec69b41f183c635aa0f5c1db1af107a60f481e303b235b20f4c1db1af5078e6b180031ac9076e6b8818f1ae507660d581c91abd06ae0df81ab1a9d06fe0e381bf1a7d071e0eb81c71a61075e0eb81d921ba436c68541d9801634620ebc1a31a4d07260d581c11a9906ae0df81ab1a7906fe0e381bf1a5d071e0e381c921b6436468441c98016345a0e3c1a31a4907060d581b31a7506ae0df81ab1a5906fe0df81c121b2435c68341c1801634520dfc1a31a4506ce0d58d2b036606fc86a90d31a0506fe0058d108367068c68f41ab835606cc86b90d51a0906ce0058d12835734840d1cc111a39002e6068d0e8013002465c800a833b002465b800a8337002465a800a83330024659800a832f0024655800a800f002464a800a800b00146208006832b001461f80068327001461e80068007001461d80068003000461c80028323000461b8002831f000461a8002831b000461980028317304c6078c2c831330446068c2a8307303c6098c2882fb30346088c2682eb002c601800882df002c600800882db002c5ff800882bf002c5fe800882bb2fe4005415b97ee002a0accbef0015055e5f6800a82972d4c00541499516002a0a3c911000d04b648780068257242c0034129920e001a090c8d70005047e4698002823723240054111918e002a087c799000d042e3cb800682071e4c00340ff8f22001a07ec78d000d03e63c5800681e31e2400340ed8f0e001a06cc7530005034e3a88002819f1d3c00140c78d86001a061c6c1000d030635e8006817f1ae400340bd8d6e001a05dc6b5000d02e63598006816f19fc00140b58cf6000a059c677000502c63398002815f199c00340ad8cca001a04cc663000d024e33080068113197c00340878cba001a042c65b000d020e310800281031874001407f8c32000a03ec617000501ee30a800280f3001c309800480ef001c308800480eb001c307800480e7001c306800480e3001c305800480df001c304800480db000c303800080d7000c302800080cf000c301800080cb000c300800080c7000c2ff800080bf000c2fe800080b700242f8800a80b317a400440578bb6002202ac49d0011012e24d8008808b0da4002404386c20012020c35b000900fe1ab8004807b0c84000403b8336001201bc193000900d60c88004806703040024031817e0012017c0bb000900b60598004805702c40024029815e0012013c07d0001009603a8004804701c4002402180de001200fc06d000900760028025000d006e0028021000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x306a1cac18f01460e520b0c191036a05fc0b0439f9fbe3f841cf83b0891b000449188f911b5071e60e81ad038d0f666108b9907b1122e0c786850d0112261ef848103e1022e0c78091011512162448a2f08a1120e0c780c50146022a1a6c191069911fe0c780a701150dfe0c7839486fb2c1c584837f06f90cde0cb8a2115250cce0c783328013002419b447d839222fa10ec005043911ee20d8c9d083911e620f8c5508310b2e60a86fb198a0b0a0e8cc1d06ae31fc16541cf982e073c63681d086470c8c60e44739052306a237c8251835119e4138c1a88c3208c60d445d800e234222cc00111b5115e0cd8bd288ab001448a445392fa307a0cec19d0bd5113e37c8c14889b1bdc60a444b8df63052223c88b1839110e4438c1c8327064c362443f93ea308221cc9f7184110de0cb8a92860f0c1c60f4435930e307a219c985183d10ae4c08c1e884706440b04421832e127a20bc1950f35104e0c7808a822f045c60a41198232305208ec11d182907e60fc8c1883eb07d460c41d583aa305a208c1cf182d072e0e58c16881f074460b41d383a6305a206c1910ebd0a4e1498c1a852b0a5460d4297852e306a205c7cb182d10263e28c16880f1f1c60b4405833a2fd2201c00917f50fbe1658c1c859b0b3460e4279831e1a02127c88f1839078e4428c1c834700242f64049809218fc60b40cd84f203346fb8def1bda068c0668df7024e37b46f78df90e6637646ee8dc903c636b40738dae8347051460a40cd87de093c6ec81a308060fbc06681e31b9636c412583b90372091c0ff83c9048a350c6238d4488070fbc60a8dc51b9203340f141a39b8637240d181e2819b36b40668dae8803088418082d0839b073460b43ff81c6037c0be43fd982a226c34982ec87f730640da817f03e50fe61858061025d0fde256817c87eb3054065814302310fce5108a2918610f261e48d56849f093c6f043bb877642921f8c3bb21450fbe1278de2837306e46c143b98772364a1f6cc1b01520c2c14743e5984223ac53189f287b3308423288eb13f50f1e7c683c71f1d0f5e76188371d890f567ef8a171fc10f4e4a8894f167218f460b804918290f4600f8188879f3c040e48efe879b3b447698ec31d8a3adc6488eae87973e344c88f8e8763288c61843139042306a136c575169e307a0f5c56d03d5092617c83b10315082e07282d083f707ec60c41f188a2327a0f5c53f194107a65098a0f1861075e317894883930c4c60c41c7983a0b741ab41bf848609040be41ab835a0d5a0b9c18d0c4904e60b98775182d049660d878110622092091c9bb136e060a077c13318aa04e2005c1bf079606ac0e381db1c3e075c12481e9001607240f581f11bfe37b47008dad0416048c6d78dad1bde37b46bf8d8101de1ba460a41239b0e366c0928dad1bda048c6c741259b52365c6d38dbd1ba204946f241e983d236dc13681271b9909261368127049237446f3800b1c010f2e0d88e48837f397472d83cb1c9606fc72643cb83b6386c141828b04f706c472341db84f60f2c1278de703b609246e943cb9bfa093c6f08dd91bf637bc6358dec849f076c6e78dcd0416078e0e08db283b707040f48db88383093c1e583cd03b6078c1e481c0879b06e46c243cb877236521e4cd5300d235521e2cf0d000e3c3a1e1cf47000a3d221e0c3c1070a3d5a1e0cc1f123a3d5a1dfd0150922404a1ded077167641d21ddd0a10b5e427a12dd0c1033a430a129d0c90012432a124c1e91b7a096c1dc81eb1b3107a612981e9037209220f4c3b91b2d06e66bf81e9182a02546c041b19c7a06c471e81b9183a1e8471f41b1982e06c471f428f851e306a1dccd8f015636421dbcded1bde1d243a1818a876b3e1c7cd8f9d1f1a3e3c7c08ca51eed013660a863d181a01321d9c92114aa18b44a443b191ca25421d7ca5f14b230c21d6c83310620be21d5c9931332062a1d4cc21074633dc4fc43a7958633a456243a58742212c18f43a393e230821d0c84d10a20be21cfcfdf1fc228ac610421f87b2087a020c4150082106a0d9c1b30f4230721cec72d03150e6e111822502f90e6637f8c14872f305c0d2816b982e05ac10081d2872b0894045406980d230621c9c4bf097a05f21c7c5490aaa30ba1c4cc2111d6293c4dc8b99070d0b1e16382d1192622421c3c9f318410e0e1478295006a0a86150818886ff1d143a38c3086fb2c345848b071616062c39f874118610dee82c8b0f20b50de65138a2d031509c61388c4f04e90dd629f8ca286e729ac53b8c30865b172419643718fba1f64618436f923e060a1b6d0a70bae42a21b5cc1d11661fec4454369913e221a1b3cc1903ee15dc63a81f886cb210c61843639cf23a3a1b0cec3054a3b121afca7914950d7634e882686b71e0c1a8435993f630821abc2c718390d5660d8bbf0f02208441486a3021e0d465df82fb069f2bfc6768b02869b1da43af4199a1120664845434b831623944fd43499f623f1a1a3d01f032e40821a1d0ab06850d164158c1a864f0c9c85a4343864e42ca1a0cb09160e30c219fcbb9176230c219ec59f19121652164cc1d0592321c162433b9832141427f81f8867320c4415433797ba2ee445c8bfa866b2bf46808b0086671b1c34043318ede062a197c2270b350cb611385a08657252467889468653286c6184327a15e)) (q (ReplayFast.packedGroup 6 0x3e02303ce73041239d2217cfdf085e3f82302c0a9025d180e13d828a8c033a6475045ff8b5616822fecec3108a3b121bccfdf06f23f8207cc46701f20c4a2fdc35901820e1a11cc8df08b108de11b823902f910ae60f842b19d60a8a2fcd0070a1a40222fbcf2911da3caa2fac7610819176e26884fb09a63ffc26a828d0bb5179e41785e68be7062c12488e50be332fc4a745ef8ee22c3455e4517983620c428b45ed881a060a2f5c18b059e23c450645e9860604ba2f3c835186117967eb8fec811b023420945e39fda3ffa190cc1d06060b160db82c486030c0419045e1983e0be40c588f10869177e59c82f08bbb1a9c18945db89b240cc2ea90410bb3414483045d5879e0efc193849504f60d0c14545d39066062a182c305185d17467508eb68b9f252c672894c8b971a2c13c45c78d2227f21f7c8330d42119a1a5cabf02062b1a0b9cc1d058a31ec1f7410f8c5205ca07ec10f01fa11ca057c949015e2542095cc2102560b3c348834a8b8718d439683988b7b153c1ba45b5984223ac5d683868b6718e459c89488b6330545308639182a1a4c453844e8b5b149c2a045378a6e306a2c5cc21175a0f922c2c5950b92306a06ac0d101aa05f22c1c26d0ae6114a149c29318ea0a522c0c23f047a142a28bc78108e508ee11d85168aff305c2088c6f03a915f62e4833c8a0b0be441f85048af72e642d782270b3515e611a82330a1515de31681728aeb06a40be456f85fe0b422b5c79f0f3a060a2b4c62f02e515960b285638302108a28dcc1501a2146a28ac3dd01a214522b0c165033e108a2afcc210d162eb42a8455d975a23ac56045538f3a0d322a8cc2111d613da2a3cc150d1e1cac176433998361e0419c454383160be447984348a832b1c56288e70a7b1dc40c5453b952e2a640c1453991c211620d9c1b7034a305c44c81b3049d14de34e852d906614ae1a28cd908cd12ae54b84aa8a2f035c28b452985b2035c11082d08a4f2c2c586818a8a4b1a64245448d91c212320ecc1d9182912ae471848c87ef12ac1fb45238886224411d88b3183514862e485950a3f08fc11e817c8a3b16ac11985968a3730541738091022d0bd616e82f5088d14660bf84228397072c63c81cc8403080410281888a2f0bfc16e81a105a11456053809106fd0dae17582d706d5144e60b82e70a2305940e6450f8db609e2286ca631841142e1c5838d02f914265278c208a0f2a7454f81828a0b0c7c41c82f889ff2a7427ec8f708b113ee7f78fd31f6a3efa27bcc21149e0e1a144d02f20160a2227acfe51fed13ce7dd8fd489e33eec7e744ef9f263ea2276cf671ef909fe7b38f82848f091c13f44e99d923b7a273cec91dc913961e08eb289c73a7475944df9d3a3ae2142c2851d1d06c60d88e6a89373944735446b836239921e4ce511cc90f161e183c91d950f0e1e083c51d690f061e083c31d3d0f0614283c11d210a1613e82851cf509f60d8827d1ccd06c613981b11ca50d6e033806306b50ef6544865687772fa432a40538afa014a15dc5e5057505562f28154853b178c235404f8bc6013a0e0c1c1093507fe0e08ddd03fe0ef46fa4273838209cc14e8dde833306641dd44978332125a1e7c3cf092d137682b906689b7415c83244d9a0aa419226bd035208d135681a904489a7400c14844d19fba3fca267cfdb1fe513367ee8ff089973f6c7f844c99f623f22263cf891f3d13167c58f9e89873e2c7d044c184323dca10aceeb042912be7768214894f3b0476a44a59d7e3b52251cec11dad127e74b8ea88017002c743449d80163a1224dcddd04e5070624d81c11b69126e6d88dca84a742e4129428ba16e094a141d0b9217909ee85b90bc819b03347374245819a39b2005c0cd001639c20edc2451ca9033624d827b05160a0c06681db1c39126e1228e588933091472b4253a176094a193d0ad064d0eee84e83ba892f426c1dd43f1a1320fc224ad09707e106668398198879f41c40cc43b9a0de0ee21dfd06d07710a66835829885234044148428da01e0a321a3d00d068e0efc80c4347868e409210ccf3704310a1e79a828685033ccc140427f9e5e09fa10acefd042909de77d827684973be412542479dea091a1e4ceb1078b3a6c1e1ce8d078339dc142ce6304fb06c472742739be607fa0d8c3bd03620a1413e8e151be209ca0d8c1b11c810ef66ed829d9b62371a0dccd450371096e6a181b884a70a74129825b218d094e12990ce853b0a741de825b21890ef612990cc8333066484383bd20f906660cc909087730ee484283bd20f50ee60cc908e85330a6484183bd20f10a660cc908c85230a441df901c85230d1c814428d851a0efc80d428d868e409a144c289077e405a144c34720450866144828d04323d12146c3c31ea50a261e08f60850f0a1c14482191e850a261e18f50850f0f047af428185020a1c10c8f40850f0f0c7a7428187823d7213fc27f0502086479f428187863d3213fc3c11eb5085610a827f079e3c2a13fc3c51e3109de14c8277079e3c2213bc3c51e2d092e148824b079e3c1a125c3c51e29091e1468247079e3c12123c3c51e2509161228289019a38641404245836239120ffc1ff050e09fc13b8e1683ff06c472141b984960ee40dc824703fe09141e4449380923052247d07f04da42021d8ca9f0ed61fcc20643838706) (ReplayFast.packedGroup 6 0x1c3606089e913ca04b2384cf8d13363e3a383c3611d99180e2d4819c89e32bec67e8afc85131bec82484df1d9a3b8c1258f6b1f023e5c7d68fbf1fa63fa41a3828720a2137427184e9048e13b427784f1051240fc8269063077e0664193860306860fc414c905d06f50a3e002818a806b0a5401a828e8e032f8433b440d8f06103237fc0a90902105237ec741066d1bee77882eb1ddd03360668e611cd11be67d283df1f4517b628385ec8da31b4410d46f78ee623ac37acabd19fa2afa379cc1700920b9c0ea45098a12254236fcac119ce2b1236dc6db0dbe060a377c207040630ba13cc68904f1007e240801e8ddb393424d8c171cfa39fc3038e5f07911ba65e2840286030c0460e456f844215ba33dcfe91fd60f547e584f08653286419445b391c216ca327cc150d1e1cac1cc46439732149c327867b0ede190a370cc1d01ca186236ecec305623b121abcc1d06ae318c16644a78b561672251c4a709463b0c7628ebb1d5e3244756466797362afa2fbca4f1372292a05fc44b017e113a16cc2d909af08bc16844d581ae036c22143d1843e120402083d0858f0b1c22144998932135a148c29109ad0a0614884d48497092c1404245848a3a02066c0cd1d05135e33384d6850f199c8214219850e17dc10c8f7485df0a1c7b8428d850e3dba075d001051903a607480ea85d70bac60b82ef115a30522a1c543183d1aee03886ba8db30b6406b81b70add1b1653086c48cb7245c32d4657836a195a2c2c7ef0fe21f8c2c244ff939613fa287c7ed0d16143a2b2c19f0ac9123654b848c8ac712e42b14439887230820fec1fd18311a0e3f386830d3609e2255c9b70955126e1e2849a81cf1f9c07344b7896e12e40be46cd8132062a363c3930b2d1b1634986be8d870be4360c635129d1afe4758bad13f91af67ff828c81d703ac0be46bb8a4e1dc4560454b8ed61032258c4b1096605f2073c68b0a95038606e80e102f9036e06d80e718291ae647585b28d6f04d462581368d6b126426a46699fd20d1e3348ffb068d0a4e1498c1a8d6730541768cbb07311ac63fc87f703051abe5d384048bc7178c14644f59f1a32947c7428989ea0a221b7c92106dd16762cb8ca90b391ab60a2874318290e161c2891d183d18fe60d8ead07ae3adc76645f9982a37142fc43b5876a18fa30ecb9f0c390a8614f82a08d5727144e481828a972724353827886bb152c1ae43cd9da60f347568eb68d3b07fc2fe818a8cbf3b0c32f8ec48d33029420946979fda41847ff9051051a1a5633390408d0f1b9c372818289ef025427b4685825e316c0984563836a158a340c41b193210621b4cc1d0ad60da233fc8b3062519f6054841a8cf72e6454a867883b3226c349844e812b02540ec46799582335456346778ff62efc5c64675945a149c339c00308520622338c8fb08b119be5cd8b8c83f330640fc8c4b03f514e648f85388637305431c831a804b0094010840e8c9b04cc015812e827b04f400f80410311182e60f83cb1f2d04b64a880af025a062a09ec13d013e04d21cec72b073900de0e680370821050e0a08143185d17e631182728bb71b7c3cf864b0ad106560ca818a8bab032c0728c1501ce093a247c48f20a6137432685d484b7123c2fc860b1f3a3ebc7cb85da83b7096c7308c19182e393430381db1cd239f2269c48f0ba912662fc84d28513182c2fc82888533123c14c43478bf20d1a1e2c25b0931091e2fb8246850317dc14041b984b606e41e28ee4850f17dc14344c18bee1302122c25b048919b612d81da836306e412d81b0819b096c06644e584b606e427243c384b606e41e1446b8372096c235466b8372096c1e28ede850b096c0dc828484fb096c0dc827c84e7096c0dc8272824f096c0dc81268783096c0dc83c11d71127e005849e879f123c1e74199891e066224bc48f092d0ee624783b8877f123c1df44d78c16135a26ac60b09a90a362fc828c852317e480282908cd3182c81846678c1640ca332c6cf0da6060a331c8ed1841008e0e6802303a519861b08ed08cbf214c427818a8cbb062c29388f31601196e47c8238887310fc67284388cb326fc4e081828caf15b40c081f28cab032c09a41fd83ea32040fe461d94a21872197c5c9065d194e6f787331bd919462938a95069d193e54a8527158919361bd90608c8723a40c546418372096c7308284823b29cc5254119982a0464627811c8c7f3de460f8f9b1f3a0f1c7c08f631ed518ee24280d10a1518ae48b891b0305127606b82d903a1002e12d849d0c76397c319862b001518ee122800a8c67181c725460ba0562a6c816425b9c2204e470941b98372182c60a863d04b517de2fb8c208c6329a460a462b83b60332313c6dd0d4609e201ccc170072153c0b881cc8c4b30843488a2d0745188e6f781451bd9185e30b8b028c4302c403e818287df0fbc60d461f8e5e1cc461845c38b86305230ec693070d186e4a789510c7a2cec0e643338d460cca30ccc1d036e0b2618182c8811b026c046461782522bea30ac5b70c27168c2d046118e6e1cd461845f385f217ca2edcfad1f8a3f5c2ed460f85f2062c47389508c1b306c5df85168be317c44a8435d8a8a30ba162cc1d05fe0b12108ce73042239d20ffcec310823b120e0cc1b05f20eb41ae41278382049c0ff460b84b601240dc46099ed6))) (q (q (ReplayFast.packedGroup 6 0x62a0dcc1b904951006072840083b3076460a42cd983a0b5c11782cc901f132c7eb86b51fda1af42ecd049206e0dec2ec477b86c6137a1b6cfbf1fb213cc7f68fe90d7a0db2179c695207a4144826906120ba0efc17946ed91ea23a422a45a783a6310c20741db83b61dda2adc6ed0eed0fc67cc877a8687203c766414d9bde05346f642f383320a6419383f105060d0c129419d8ab6169c0ce42d186060b420cec46305e60672287c6a30a1d20864728989129d206629b8517031520565e48bbf1021204e1e5825a90230f6c39b480f87ae3aba2bfc57f03aa04e455f47f98c6a1e1a094c8f302522c121d0cb0b11e62c120cfc19f074114f629e83a68d0b0c2c097465d81520c2c342407780f201cc03b865c8e77120439d47b984061ee23f2c28720a107c606d848103e108b6034822c8f6f1f943db47a1a0a203ac34a444f8f42113a366c44f0d9a0bb2305ce4d182e306473086070ff113d63bd84f50c15202e7c0869a81af036c06b81e28fe31f341b08ecc8efb12043f8442d842a130412d4425884a10b461741478b8a1df2094c147025120267738276900f4164587905a900b1f8c44d84468e9b05c43a648039cfa1dda3fec5a50b41189e34586268d373e5c3bd448b8d36122a3fcc3c906c51fd6119823502f91fce02480471291189e3f3862684371f9c10d47f1814a10523afca610ebd1fa606189fc8fc305fc1f647df89020ffc0f844178f022c343b88831082d1f6e1ff86988fb313447f686b50d7a17623ebc3631d4508ae0208415042e08aa150c04105410db6148834706d91f561b184e2832b3f7c7f0842f03291f4e1f88342832b28b40ca478f9f2e1dec7df45e397321e3a144cfd70bc60a223e8c52716011f3e3c480050d39096e7e58ebb0c023b9c13b828d1d6e3b342628f851dc63e6c12587751ed613247c0825a8f9b3a8c322cead0c7e3adc32247cb9dc6092a047c08f082511fe053847f0082023c0c447c981520fe2330cc15113619823e3c5b70b4a166a301c2e90c051f1611387468f87037c052812e8bb3136434a85d909a51e6e16b822f0f350b2660e80e505911d7e17c875e8f8318d44a54357983a0b5c1ab45e1983e0b3c2f0818b05f233ac47284548f7f23ac5cc85fa8f7b3f047e98fb50cf51eee37787b985ca10423dbc7830a951d6617e8132874308f43ac430987420c223dac2a70bfd1ece0c186a58d4a143a3d8c463185d13be27684ee8f5f285421c47ad82d2108a190cc1d01ca0c82157c3db055d1eae47583a284f31fe413c47a9828603ba180c6d706011e4e66c87928f430264176438380820e0a13cc6a704f11e6e181820a8f330bac16b824e89fb238c27e47618d261d823cbca8314e20d02214cfdf08523f823cac2330f09100e54084028f2701cc03b87868ce73f7c7f0842f0ce60de23c8c07100ea1e1a199c68906651e3e47583868f1b23a42ba478b91c623e422c412982521be23c4cec305623b123c3c527160a0d3c479878103151e160b284228efb0f6c19e47638f020d3a3afc5cf0c6a0922359c6b3073218f40e646138ebe062a2dcc5b90c251b5636a862d089d1d163b1818a8df3307c1518cc1086915de3258576892b12541a145a38b46169c61746618d2616c43b681cc89bb0bac16b844286db0db426e428986da1be4144448f86da123a12dc6f906da096a320c6610e8a1902269c36d09a513be37c84ee83731d1433081b889931be426443498df20d220d8c745036113963a2866109c90f0e3a28661078511ae3a2846a8cd71d14330866a850b1d14330828484fb1d1413e41278e8a049a1b1c66106c50f0633087450781127e330849e801719840058e971d550c9e1b6832686870db41a1477b8df23eb23bcc6611d291dde3308e928eeb1be47d742e185c2080c0e9476d94c218f4227476194c216d23afcc1f11e6150c66082a2874b168c2db859e86130e94184831e8ba720c42e9475d82ce108a333c3611d5919167678e9909c5139e3b58666821f191408744e189ce092a022c5af09c223ac563403b808a00ec0c4473591d61cd21e6cf7709ea3de21b6c36d214e2f24854436d86da306a161cebd07990ad61768cbd05850ac615a82b103111d6e11784a68eb3059c28c46619d1208a4745423198363abc75d8660845308c460e87fd0452306a3abc3db0b921cde39b85948e63298439847558b921ce23a9c69520a115d65858ac6835f06bc2ba44e989d2091a3a8cb0b0cf11d3e47982a28e9b16ac13a474b839a04e456047478b920fb22fcc16902c109ce3a282730bf11d166d680db1b5d1c1e7518eb70e0d1cfe1468f848e7b3084530869307451cee06584508e7312a41ed85fe8e6f32bc2cd46538952129a139c273024e194c6ec47359842293c1ac47338d522832398c62d129d1c9e0da81bb05a506ae60e82d7183a08bc0d541958852289c0ca47238092011c4a746fb84963b347714357983a08bc1ab4493929e186c249461d8c3a3082125c6fb0495091e37d824684ef1bec13b44af8df612ba10ac6fb042906560ca81888e43106c20c8491042e10d226ed049050e414426e84d306f641822b7c2d70add1c7631c8c168e3330545308639089d0ed67c383b48e2f08d41f180a501151c567f684fb0e270f547e546019da20f341eb86008e2317243c18c1a8e1f0be412486370b9d) (ReplayFast.packedGroup 6 0x4ca07ec78101f922a631a844a8e7b33cc39e48a7982e306460e81a10591228e7cd84c88aef13a41eb8576914315dc27283d709d10b4631a86d884ff40dc7b1827f09de1de43de8fd709a213ec16848139eee307c7568c1b1ec6204a44acb3b0aae16f64758948848712a42de41738626225423940dd983a090c06e81728dab1b5409144ef983e3ddc1e584ee8513307c7bb83cb098e3e147cd84c909961ad41444895817603f223bc45b08ee1142448c8550a15220e332884690bb2984316832a8d33087c34c43c7983e3de41e3880a811f023c0be46178902032c22840fd9606185c07e818a8c370be430d4283814a11ea129c28304a50a9e2e482a70b411e2e0df82dc8d2f0bec38044d389b23efc2698fd90d2d197e11487ef0b290b2e1408fd309b2197a0e8c533183207443c58c1903a20b2a3c5cc1514c2305c113888306ee23ac2e483db10a20cf42d085fb057d0a263bb8288857f17241138573183e15b460b81a504da0e14297850b0d86029c149825504b2074c0f081e5057d19f6113838d10ba142a165cc17044e220c28a850a84f3307c4c7842b010a253a12dc3db0cf9074660c856d112230545308c1b182e0ddc2b98c1f034a23ac13683850a5e0e2c1c685790f16074412d87f104f2061c3c0878303061e5439882d305f20a2c1c8425b859615e442883db182e30643038e4d1122370c139849b100630545308ead18360ddc8348ff511d6096c60c88910fee305212dce991d4220fc76c852f070a3d8c726866d019a002c75384a31d761804260856d06f615cc60f83cb20923ddc60b81a504da17ec1c386c3012a42542538597110a40dc180889504b5074660b8c1d03a20b5c180489d977e1efc3c3489584aa3b0a361ca95177e1e4436187869123305c17381a50a5e15e418087170a150c0660b83010ac11ebe5d687ae911f085c47e86fe911b085c502841e8cfb120433e488b812a0f92444c58b0dd91ebe34887ae910f17ec0968358910b0e2c3ed850a85970b2c299468994f222cc29b835686bf1b8c1af403d807a14821abcc1f05f2150c324830685970b2c60c83568b3b3fa40754357982e0b9c0d287170a5e142c3ca830182ca07840e942dd81920b72165cc1906ae14cc60b81a5044e30541808573183e123448c8a4f11d617241ed88510b4215f42fd87350aa216a42d28a95012a1a2442982ca86af0d5c2994511965e2c1c56344218f7a03aa1abcc1b183215e42b98c15182e06941ab883d07b60cf42db86d7183e123448c88eb10a2167439a85510b5202543448511059712041ed8c150ae6307c48c85710ace305c0d28377087a112434c850b03221e540b2818303c20b840e9862d0e62109461782eb132210840a882ca910705940b0487b84a20934330487983fe0eda438c89705d9219e1778f8490cb089c25f839310bb0b4c4154483847e120a42dc4bf07260a9c34c45c7942a171a374cbdf14f61ba242bcccb068921560d487848a7314ec29c818285a30a0416848539676155c2a78ac7157e040c0964007800e30c241ecb99107914461d9853b0a211c3660a84b11045144659d8557008a2c3438643b39676155c1d943918d1e28544fe42c1982e0b041c8851084df1374137480f86921ddc407467d8b9219f2166c1830a761dac55f41ad983a06b40d58c63059921462d78b990b391f8660d85c9047a1f8209bc0c5026d213e47186708f271f8c2e9880c84d309a413181cc851716bc5cc859684f709ec14540778f2601da074c0e90add0e0e18580a909020e0a168c0eb0bb1038611782d701c20b42426c5e7176e119a424cf6b0c7f18fc3e54847982a298431681d885bb0b740d082d09087049c1e447a19f0a1c267cd877689db0f6c27641d1983a0b5c07481d085b70b4c16d420b837e082a32fc4d31fd21e8483044ed8b8a16521f8c69b07e21c24276865f09d120fe0d0879a907b2a543804137814a04da3f8cbc711fa13c226fce991d42137c3f848379fb23fb2418c42b010a173a416c68702391dd605486b68d930ffc1fc427f84fe1a6c1f883cb1ef213b22bbce99078613a4333824684f31b3c13c44af92361b242bb4219895e086210ac2150431130625784c0864f08542604283864e0a0a13dc32704f513263ba84c88ef31dd47e247778eea3f0a122c2450ef10336066877884ef3ba413b47219cfe1dda2ebcbc90bae306a359c6b3182907c636b83db03e104a60948c1e8d031a0439045238452148a402c8051839178e2f18c208f172a5c3c547bf8f7e308227ec9af09f91b5636a8c148603036c18047478e8e306a170c2e1182d1db63b68c14808b2cec0224755844e1d5236cc557167623ac19546bb80ea1aea110c2210db1189e4dd8626833f12cc0cf47b795321eda3fbc76118410ad615a8c148dfb296c37e4717818a1c5a2edc91b0bb5195e32b8c188aa71fdc54c87830aa50d0e1a187cc8f7b1ef4610403b806600ea383c7070f990476527811c8eb3050c3ac8c2e8cab050c32a467f8f0619fa415c091090520a62d783e48cff306c354867e904f0df421b8340904b16ac2cb4823982a0df4293868f05691abe17582dd0885172e35385ca812f037c047c097011d19ae53286ae8adf06842b742478cd6091a258c8a5112e0d021f4c3e905a612c40cf46ed87b61cea1a1c3430e0d092e16785270dda)) (q (ReplayFast.packedGroup 6 0x2b1c08184670dd90e861c2838106ee10941ed8c1f071a23ac60b8c19034a116428886ed14c6116c62f843107b20f943df809500e20be4391894f0d86307c60b81a504da159c2b883a1000e062c04282a3111a16dc3dd46c38a7e164c42d446794c6221a22cc56d096a14fa038c071161a03b43284425982e15542318602800f288c2128a2b000d112e31584fc881b13f422c8217043e1df21c8cabf158e040c12442bf8902142c21d80a50d6d0a9e1ef836307160ffa05ecc1514c223ac5cc8ce316da2de415383910d1e1fa44fe8873145a031c05e825b08cd0a9e5bc8b6d16ee30544558b99182e30640d28be119c62f745eb88cb054e21f41c08c150da61b3c4758c19183e196c33282bf08962ac42f6840d030e306c113874688972b04067834e857f29844758abf158e040c29382f90c6a07c44a342a7870230545308c17183e0a9c59d86d90f1a18d446342a7983e196c60a8a61182e06941538c1514c223ac136853f070a0ddc1c68393031e1b0441142a787420a9c46381390c6a112c36f42a7983e305453088eb07420a9c2c884bd097e231c4c786350fbe2322153cc1f182a29844758c17034a0ddc29f8385071a1b0c60d858102c20afc15348cb91d615b425a838507020ddc29f8c1f16762afc56381030ebd112e1be844a9047208c32888c715822624067873103051b064c786c091930e144a748c791d6208c328818b01db03b456048ab983222aa07ec8b301fa062a3f4cc150d1e1fa417648ab96f2305c2a781a5095214fc0e8483b8172095238fc5150e3d091e75782468d0b29fc34f8a0c8b4f028c34241338b4e305a082c1e7026504060808105039911ae6ec862308d51c7e1fb88aa8ccf20ec2824631894215b429f455f9ec613ba24bc497092a09ea232cc211376157a108c4650c6108367398e7518320844106412f81561c7c09743ed983605e41f644e1977e175c60d80a9008100e660b82e700710d8e4dc848108a106e613983c51cd2200c1e4836309be3a641e181b90cce138234bcb9f0d2d23162f3899f0425230e59c85bc916f305453086390899047648c811c826f1f0c45b8136917f0bec206420b8606082a41ec9b9107922f61c9857c91771da454c8abe88070c440d143a79786100a182c76f161a0e9a17bc2f70609075e0eb888687f70c2c1fd48b78622050a427ca97109d22b63fa88248d73298435c46f7975a1bda198c527158a1e3419846f796721bda2fcc2230bf122ae0be839b0bf1220e53086390655211e44f884690f72ce43b48a9f0631211e3328442841b08340c447f994be2f5c5ca840481cf1b9407347b3982a1a4c18d47a185521eca299c1bb0a651e6e0bc829a8acb08cc2b2477f8c66200a3a6d069077d1c1e2a981828cff11842378cdf1835186e3b78b0d158517f62e08c2e8beb0cbc60d41d799ea26ec091836f03ad166611385c90b3115ce5d682cc85b3032416c454b8efe17d2179cfcb0f7a13ec1a380eb05e514ce0da817c85b306dc18182d8857b2a8c32d4297975a1dac2a586931136061c15e82968a57032c18580a9090204f227cc89b0dae110a158cecd04ed0a3e420828f0561132e5828cd91601107660d8bc70cfd0fae14687a0876b01c43b8879284ff0c0c3e14269982a18d4396844a84c73054369884684ab14ac60d41ff915e11ca01dc03b0a5d015e1ad8658807700ec0e88c19114e14cc81b841d20d223ac2b98c1f07960fac7bb856d182e181c7568c1b1c9a19b4066800b04da0e141bb85791ec60a2c7da80570af2320460b82e706021c5c2854057982a370c53082730936200c7538ebb0946180426084c7069207fc60b86071c9a370c139849b100619b40668ea71d76180460a8a611ec615b41f5833d179215cc60f8c81070a425413689ad1376290c7e5805704d2182c74c870709c609dc270828d1ed60ed413f84e90f363b620ffcff503fe1fc467989af13661e043c183a303061a3c26541ff983632042b98c1f11d60e142bc8597182a29840ff8f631c9a19b4066800b182e181c6e182730936200c75384a31d5a3aec30084c1212a15b41bd904904aa165c640826304d60c0444242559d323a843cd825489970be439842559db2204a0ffcec303fe17f412c82550c35107629989b11f9626e47fa826d0ada15cc60f8c1b16fa01dc5b88791138241a447583cb06f63ddc8248c81182e181c7568e4d0cda0334005838506ee3d8c20e85791902305c17383010e2e142a20ecc151b862984361805704e601bc34784a509360de44018ea71d76180426084c7083a30544df8cf711361e4c3b588830cb1107674c8ea10f363adc76c8ecd10121f2c1468f6b1f020ed434d84c90ef2132c7eb86b509f6136435e869520a241841df819904f61f4c14c905d209a40f41a387bd09de13a430584e284d3305443d889b0d26165c3b6826880af23ac0ff85fd05f21cc44a7853b0ff100ee2d584a9182e05c460c856d09f207442b98c1f0ae2159c640826d114e306c47584a9070a2c3c60b817105c216ac1f58377071615e41c685ff0b2e2f2402b8b7d137226c44df835b160a2c0c32c8217030e1e540be88ab182a2984361862d0cca02fc0ec82eb0e9a1204052802300761072455c19d01aa30bc23ac45b08ea11423ddc7bb185d1b5660a8a610da91a2660f891918361f8c344413383ca) (q (ReplayFast.packedGroup 6 0x278c610482d95de2ba421a482b834a10c2411cae115ae10d20ffcc1b06ca07fc18f4765961a1d92247d037207a123a3edcb990a21007600a80130fb5006e0d2801d003600642b6817a8f0b12fc3c24697982a1b5c0ec455d93721a5a032c76b0ab9017e60b806500be2ce4317847e854b120409a41f590820a9460d41f383ea07ca1d3cb4d11722f7c1d343a18d2a0e822ccc5ab0b3104ee02e813a901f30840e8449d893a3072405c3c110111a1650a86848f8318a44a544b1982a1c342588268805b306c050802d0529159644b88a51861131660a8a6111d6151c134834b03150a7e54a829e897712ec2b244c3898613141e68f848f3f3ed419a47298f3e08d428543c984e60f22282c6a914fe1ca203cc89b0d262eb403c44ad820e03ba1b2c98d131612b41b285048f3f003c00b87f48dff0f6c37f441f85f21f0430742519842048c3fb424d8d82263c31a879e8087093412881cc807f00fc021841e8fe739a440147e9818e0e8a085c809045e3b62078c0f102160d3a3d8c45108ee1ec23efc51f055d1f3e75d8ed0883705343e74033983e3ddc1e5880a805b00b4019841a866b3d8c14683348f8b2944346c6930e0506060c08c1889972f642024335a06e307c7bb83cb1f0a131c34641fb8a4e132a0e1c527066906060c081fb0386108a28cc17f0a32070c0fd45ed8c9217b215ac89b0569101e2038c1681f3306c45986a901f11eee3c087f08f5f19d458245fd8a761b7a2b0c17f0ac10dbe0c1836f0bf919ae25883410a8e056433545ad967616b2346cf9b101d0ad634682b48f4709b429f44078c72101a3cfcce712951e6e3b9847e8eb7306c0bf87468e973e041f8c69b07e23e3a1d0d05109b60e8239bccdb0811052e229814b08651cd62488a7908a11186512818a817711cc05d8312868b0d143cd84608e5f175c5de87368d8718bc46141938d22064a359c6a1142a2832352cc1f0a6e145c0e086128d33306c34488b30a2d1276117849c88af2eb441a8a251646115a33acb3b04da14fa333c38f0a7d190e1f782f88bfb1aac2424459967611622fccce7129d17de2b38571185d17b64c783068b9710c429f826d15f516f625f82d28b2705f41fb875c8ad3293c2de42398c5608e21f8c69b07e2265c7c643298d420ca450645358f3e15a227fc4a90eb5135e0c3878318361f1460c447f982e15ac203446997462c2436f42d785ae135a202ca61174e2cd44528404886315b425a853e881b149c3b2818a80132d3400441c794f210c2086c4b5028d04260368067027217b2004ca830011040e361895080eb16dc2fe406f984201bc03a82cf136210fa046c6cb0d1e298439580578c72227c381402791d62ce4234832a801b015c01384bf097a03542548b990b2616342c88a9b070a0e341c0850b183e063c206818310f6305c0e3800d0e02040c60d400d897e142c01384bd01aa2e642c985910e76222c006405780ae06341c984bf097a03542c9800c80af06340488392806f0be41834027897e12f406a8593004e06341c980910019009e25f850b136216442c984bf097a035404684a90cb221ec4dc8381183e23ac25a858d0a6a14c424084510a1a145460d8057110a02540848027021a0ea401b8675083511a659c86370c85119e3158381183d1036471840c848b091473980cd0cda39347258c831ce9069e60c8c17034e1e8a1c8cc2114c611a214bc7eb052d0e0e05783908583117c23341d783ae3082112c383183507e6112847e81b303640fc41a199420b02070c1a101c1124e2f88492850b018c45f41b9850a06e21dac847183901e603c83b4801b003434c425f84be305227cca730e950c662a7831889c32ef427044ad82ea199a242ca970bed0d8e1ef836287f70fec60c411d935a0472209c4f918390e6e4d985ca87131ebc610431b8e6a3082176cc1b10ae11ca097c1c9025d0b1625685f8851f211414742bd937e0af2150c9b30d490a6e108848484cb0104100425f8e5e21c211bc2ed05d61aca08bc049022d008e60c844907160e3411b838d07161104222844900460e341c5839b0535008e29085c90b0214d429883930b36029c20982a1012a1454132825f0636008a150c0a7082602542e4859b0b5e306428a825f1842154418d816b135a11fa11bcc1d046e0b1214dc389070a1124222844118320e0460f8c2102fe06445f089b9149e0d7c054830b003e13fc2e482a1053513fe47589b917c213fc4164389888a112428580a7082602541c4401f8152007a0e5c1cb182d03b658680ed16051d963b286de8f732a545cd85ac8f3708a42eb8b730b291d2e24880cb08a11c3e49d82f9127202fa374c381183d1b0e65e894c83eb31e40fa467191662d34374466f9836179c3f182548c3b0bac258874a8bef2384338457f914221e427441b983721f2a179c4d905e50a7e3f7866e84df0a7c3cd41f98272034c137417b983208040c4817b03f1045661089b90c39044e08981150821125e3f9857e88b700840264431923217da109c9190e1d00be462899d042500a60178029083500ae018802b08350f0675082311d7a18021a1cc150d26294417641b984e60f1473488031d460f041a181b8884b1ee460b431996760c621d0d061077e125a081c23f105502f654a8b7917c20ddc1c280bd115623ac5cc8bdd17ae2db41d08b3b157e) (ReplayFast.packedGroup 6 0x6be0be8191182e2dfc5bc89c1137e30742858717182a00041b441a38b6e1ff20bec6590702307c60b89c10c5618bc1bb8027118502de1e180b682f33ddc7c08c1f07e20f1c7b1415593161d0421b41538bce117209dcc1f063e30c45a58434821309b422a8c18816f15dc12340b1915e19ba047c6f30db204ca03ecc170dde1d642ac813280b7084451b845080030004610405385f217e420f40519676153c38e832a809b17dc1ae853e800300041bb40258ae2068a000c04d00021c5c01281910a1500960138025057a0e1402886211185014615e8027004a014405b85e280a3060c03e88c2809b307c1c04001804e009400087fb01b6305436586cf0da6333c1c082fb07b6120460f83850af20af4332856b0322152c2858885014a025445b81790e921d0c2f9402794c6298452786ed1829009601280b1016e178a012c17d183206bc15e8c17004e00043fd813b01b620f41ed8481070a0e2c2bc838d08a2009460c81af0af20af460b81a50e2e0034173850b0322060c03e86d90601009660a86cb0da6333c33282fb03221e0c15f808f110a02540128b3b0a9e1fe45cc88eb07060ea408180bb1452099a012c04b057a30543328783199e305c0d287fb02760094369810910da20ac47580bb0d821942012c2e1004a0144174839108e211b40298155009a054c0e786eb0e921d0c1038821031601d439c8b990ec9014660b81a5072e012c60a81cd05c2009431e804d089a01440298749057611c41c8805b0b52098413a4267916a07fa130c28f057106be60f838082fb306406d8001035e0e0460f82bd07b612042288579070a2e7c60b81a504c2305c173800d0e2e06941c0850b183e15e40c882bd06021b6403e817d0305098660a86cb199e19940c882bf110a012c130826704d60c9431e81cb03aa14c42a48555040601d42d04325982a1a4c410844d0e921d0c3a2879286030c0429f41f989e619ea0d7c6e50dce15720bec68b016e178a0bcc6b71831009e54a80a901b6009c1ef89b919ee26c44df89c109120d8c1c083850716096c1088755071a307c475817906fe1c5c04a8c15075219943608a2d144e10320bcc22702fa0e4c0c8818300fa230c60b85611831009e113800101b605e400087fb0276036c2d785890b562e3438088610702120460f837708a208443df8027017905e60bc84bf0b222e6441e8481110a222c2284179844e17241ed85a0803f06bc2c940019832306c00080db0b020f6c3ad8885012a142c24084511842036c38b8c150d962e641f289b1090208d41f18c1b0e8e1724185801f02f207e2000cc1b015204ec06d86e30dca1b5c37382fb182a11ec3ad80010e2e05f424083f88003306c2e486e717c200041f084bd064a16842d78b8d1372308225bc5f70ccd11ee1138c1a827f0af40c1413b8276307c1c0413b827630541ed8bbf18362dc461082bd14c219940c88581110a02542f1413b81b62efc60c8bbd07b6175c60d848109c200b411e823f0a1500b660d80a906160fb4016813f027606220e3cbad0f5505de3718be1038d058e0b18177097e108a22ac54f034a14fa213cc1d0192186220ccdd9024e182a090ca9709fa048432d440b98361f8c4598536878f0f1c27a869a86970d2c44343fb983e263c41843dd87b6167a047c21f011d0cee04f802b0d6d0cce00b800f00260e4c3ef431190020cca17ecbc70e650a0e53086c084ff0844530863b1829047e33a8ac680ab047c1c28381183e0be41418c21023e0154250838507020ddc60f82f9104630641838ced04fe02142e78675034a305c59c4283886a085c47e83dd0efa171213fc18b11ca11541678a2707ba1204141411f80aa047c1c2838106ee30641c58533183e128433a82f904fe040c4a88c150422308452786ec84ff015408f838507020ddc60c838b0a66307c25082f9060e19d413f8941010a0924610427f80aa12841c08c1f070a0ddc60c838b0a66047c17c86750b9e308208fc38507020ddc60f82f9060e30641c5853300aa150c042811f167618c208fc5cf184101561c28381183e0be4416882300aa047c610417b8e6e102a08fc6df1732043204dc8e708aa289c6104055870a0e0460c856d183e0be44168823060e01a41c5838d027220d404d821712ea23f457b8af90a860d5c32384811082142c1ff821f031e1df405287c30d6e11ec3b485010b9a16ec17e8055108a305a04dc83502720e141c08c190ada307c17c882d10460c1c034838b086a2bd4579809b0c8e02140bd811f031e1da460b8c19034a0ddc1c286791841047e28585330322158c1fd8657023e08a460d81c90bba060a0bdc381183e19243238003183215b403484810676063c06f83dd014a1f0c13f85a70d6e11ec17e8311183a306c02a803102f6154c20c417b982e06940bd8041084e1404333433b8272306428585630af1026e1c08c1f070a0be441a8c190ada20b4411830700d20e340c5800511ce1d4422a8575182e2cec0d2853f0972140c280833b096e0804610824b144e087c04d4845871e069429f4841870a0e042408c1f05f20c1c60c856d00d2158c1fd86570452072418980ab07b6171420a47698ed2106208fc485023e2b1c22c46798b9e116220cc67911c2060a04dc09b083120d61c2838106ee307c17c8823060e2aec55b894d12a202140c588f308aa))))) (q (q (q (ReplayFast.packedGroup 6 0x163c6ec81270ab6393433680cd1d4e3ab475d8601003630544758283004e069401287a3039e1e1c31e868f017e0e6417586ad06020afc153404d8f86007a012cc1502fa06ac014806316f22df40008027034a0e0460f8b7f06321b640d781390c7a196404181d480370e341c5838520d20f2c726866d019a002c6ec81270ab63a9c2518f630982131c0d28ff51f96032c23a878b0c2e118c76c8fb50dde20241a4828d1f0a3e6c3bb8fd709a2006c23181a50a9e0134099814102ce0afa00dc01b05ca12da00dc8eb004e006c59d84968037188c01381270ab639343d18113082237140248641014d005e2bc807f1db200a44d889b9008a1204012817d00c6069430383811eee307c0d58e4d0cda03340058dd9024e156c75384a316e22df45bc8ff51f9633dc4e089bf07be006c0c884bf0eb619641bb8f63079618ac1938419098e3a8c1618809051a3e147cd84c9002e06441bb862b0cca009c31686d9097e0694240882b0a7e09b402780cb0c2e041c0828112809f18b425f87390602027c0764017982a371406584750c46185c2318fb50eee3f5c2689069002e012473081b91ed63e0434d84fb0d7a0a4405d854f0a5e40dc28c8181100e3ab4824807105e5005e83483cb1ec6393433680cd1bb2049c2ad8ea71d460b0c404828d1f0a3e6c7da87770016128c19384c709923f2c7eb84d10196009c3ad84bf002e003c00981a509021b64415853f04da029c0b385930c2a07bc03e401b86ee01141538029136205f41c081ab07be0694240838b071a10ec28582bf110a0cec052804b01f60f4400d822b06a60a741c88555008208ac1008353039e013c22d40bb834a144a053d0491f6a3a8c1e58f631f9640dc475837b0f221ad44a784d9131e0be41bc8fed0d7a1a548289061077e066412987d305324174826903d068e3fa47e98fbf0d363e047b587cb09be1914312825a813f0bac05f408381a6137203fc83f02f9018e60e80dd06420904285402b813e00ac098402980520e0460f402980c630740e48b7f16f200a400081e280e3228427740298af22de45bf81c900c6307460c817d16fa01c418c8001088e0bac0d581a5005212fc1804029937226c40228063183a30645be817d06320ddc7b18b7916fe07244158001088e0bac0d58e4d0cda03346ec81270ab63a9c3058ea305860c2c3e682771db21f2c177800b094608647568c1b034a41a41c08ff51f9633dc1ef82a7057e0e34442802901f63ed460a880502e205ac12b8e99206e1b7c7618289161a19ca038c063183207240d5817d16fe2de44d883df0272034c32c818d010601fc22382eb0052009c36c4029834a12040e981e50a7e163425f8393110a0294014826480c70c0c60c4045808a196412381ab02fa2dc45be8b7f16f233dc4e0806318320694038800d05ce15e418087170a1501c64158381183e000460a807106ee12a4084838502522984316864f0eaa23ac60d828301f901c660a882b034a0e0460f800900020ddc3158a61080a18b40aa88eb05062084038818a80c70e0460f85571676153c0d78c150c56033c60c8c1f11d62b1c5848511001a00242bc8063183622cc0688855030e02ec23980a70705034638b850a819f06bc60a8c7d0002033c03f80270db1033e35784d50a460b1a053c11b075d018e2b08274808b035c1ef89b113722de45bf8b7d16e205f40d58247008a033c60a8c1b11661e0c05d847300c6000467b8c19034a0344218835506d6029c0d2837702e2072c1c28a6105f223ac24940d7983e0e02068c3191676153c07f878d14c20b440c540cf983622cc3c18317015611cc0c8806300020bd460c81a5019e0c642aa85490272034c06b83b103c611d411782d704c20bda067c00d034a0e0460f80bb086214fc1c287a30b9605cc1aa850b0ace00ec1ab8481042e263c068866305361cd420a84750e46118c2128074808b064413a80cf02fa091c60c81a5008a22cc0008b7d16fe2de41b58755014e0c64069840103c5033e60f8380814f2de460a824713822df40be80630f0630641bb840511d606940048001035633dc218815506a2149c1c28282808b0f7c67b8b7d02fa06ac123819116f200041338c1916e209d460a8755044e0694004876511d629842028511008a161c25a80cf0e561a3c0aa825f16760fcc563866b0f2e0362022cc1514c21d544758227034a00242e48001065a0ddc022843106ea0e143d181290d82142c1ce818b014e1a3c1498259046d03664c58436819f091c004800102fa2dc45be8b7919ee036403982ab019e194206cc76505f230542028a61073a0ff40c585c304d202544eb889701b21b7c3cb882682ab23ac2888c1514c21a3c2a3864f04be18f41f9861d14e20552022cc1514c22cec02286d90f1a0df42588635131629c419b818a84eb14542854267983e0e02130c5a5056e09d2123c1ab114d03b6475873101da0be20d7c557167623ac42e41ab82fa06ac0d78261182a2dfc5bc89c1137e0f7c123800106d106ae60e80e5035509860d781910e2e142a0d7c17d035e20fc60c41af937226fc5bf8b79138230742b583b5182a032c32c83df09121cec1c282110c5e230a0becc1902fa06bc1c6838b037e0c82026c615009905f60be826103221c5c2854261982e06bc0be83df048f3054117889f0322000438c80951109) (ReplayFast.packedGroup 6 0x1f0c3f0850a8097016405383db10e612a4025838b01c6308444d80bd1159029e02c8873014e032c2d88c20814f18e40218069039207aa02cc37702ba010c02c80e500d2072424087c3014e226c2218c21020302045308087045a0eec3d281a70322142a02cc0690392010c0ae848106ee029c1ed889b01de181432684511836091c53480f704d2308460b81a511361a4c1fe876d00f21d0c124818b1676001410081ce8097305c0218069039212043e181a50a16059c25484550ace15c42a783db113603bc228810114d209a461081c901de012c5348c17034a153c08084a907b6120444d869307fa1db4330814f081e01642d1807504da0f72053cc170c0e3764730804d1cd2085472688430fae072424087c301b621d443686051db2029c1c6850b07260f6c000851c814f40dc730800b027a128c7b182c30982306c1eb90691fea03cc1c09049013a0dec3db88130cca029c610415d82ba1bdc610405b81b6199402d85b282bb010c03481c909021f0c2858381071a0fdc0ae81a1019616c461041eb87b612042288a6901ee076461041a187b618e424081c900d2114453480f703b230820aec1910cca0f6c035851c8087010c61040c5818a305a097c81f103613c2088c81d102e13c2064c4b503d5010e52886930086305c36b80c90e16015a064c6d70086305c0e480690b6218e413080cb01dd03163b9823680870e1436b8c2114a21a4c0e480c910de2f840d280c50e1622cc38d824500ae306c368807b0c7a172408888eb0b6a14ec5d689b702460b3414b8b3b008504461ed84a90b310316064886f17b22f7c36b8c2114a2021c0e4889b00d2031406481a5184207240348243183e12043e18a410892142c077812f03220984368807b03061232062c0c5045a0ef4460848102221edc07a84ab0306086c097844881eb307c1c040f38cae142a062c8eb175a069452886931136063431682630766098407780f5018a03cc37b8393039a0dd409c8c1f101a0c240d0894e819303244598c1b004503261bb86d7184229440438693019208b41de88c10902072444d80690f8623ac202815d02460644285415d94961afc0ae8111048e22bc03c895d02062cbc1b983f308c1032644d80810c5a03242094111983611f432e81110685098652886d71136098434b4087810e0214122426d8392193430280ef025e080400284e1024a062c35680d281ef03dc2564269810e22a2133c7d320d20a6212dc22d077a1e9a064ca550dae072403483150e061c2c0a280c901dd027684a80008063027412d8031054907be54a81ee84cb12d43e84261828a1f1212fc3610df508ae74c822a84b313cc0fc8fef01d60a041d0425787aa3f2c7e9425380ea11e2123cc1f0701091644d868c823f042408f406d9142157a035cc1f154623e40358c21002e01b20fcc1f9184106f60de8c18835329842f1410b8c4606a410a88090562042c76c8eb705ba392c08d42419f961ef20cbc709032e08fe1e68f80847312a42e487b4846f305c59c84068313089c32940218402062401081ce84630be43e082488227044c3908e61079107ce0f98c18845f16bc5cd859a83c72c3429382cf0d22078a106c4e9041a1f52115c77b0df60554111c36103a50856401863301f907be5cc80170ced078e6108bad087d01f660b8b3900f9078654a8a9b028d0756098823080fb18bc03e402596721dcc31b80890049074e75687d482eb306c757836102df3adc158416d8896060a0afcbdd02de05b40af8175067e0a7a0e5c7f50ca503f607e87211cc2210a0e3c8430fad06e661081b191d62eb439e87f6835f0114404404f893e013a031c1290262128c0228062835704a409884a30462018a0d4c04d0361065e7ce877683033e743bc417d9f3a13220bdcf9b0ef105ce1778f8682d70a3426141639d9e09da0aacecf0f9505061228ea4827b0914753400b848a002a066c0cd1d4904c60668ea68253033400541278c82138a08dc6411d45044e139849a81ff09cc1e240fd824e126a036c06d047101462a6805081db071c61040dd836a058a06cca990ec9035e0d4878481a70ad460a40d18ffe0a12067c5c9047e0f8c2cd40bf93820c4205dc2230ac1029e4d7884e813f1f9c1cd40839232293c091835e80ff247c4e2848480fb305c44c879a80e3120432e404f8946013a031c8090429013e4058214809b049c1e2404598363ab41eb87ce806b1f8c033879d0ece0a12014cdd90c4606c2012c17b182d006e0658481183617240548581006a04f200bcc19008a26c41ef89b902fa06ac00b85c10b6e16342e48c1b0052018c5bc8cf716fa17140008377004e3764093855b1c9a19b40668ea71d5a3aec300858f034a0e047bb8c1f16e20e141c5838d00363054012854f08aa04240b8803b0cc60a0c027848103c2079c026404f83a6103c175863d017e1e1a012c3df136226e467b8b7916fa2dc40be81ab008a0e0460f8f770052018c00b85c50b1e17042db858d0b92306c6ec81270ab6393433680cd1d4e3ab475d860100020ddc00d8c15070a2dfc475840505060094101804f167606bc1c78ac70cb2065c3868711116a2d340b9404f834a120429f81e103ce1f0c448402587be26e44d8817d0356011400b85c10b6e16342e48c1b0052018c5bc8cf716fa17140008377070a2dc41c08c1f1eee)) (q (ReplayFast.packedGroup 6 0x3cc02b80930112021473a80a7070200941e58dc501fe306c7308e69042a04c416181291d5a0f5c2528c15021608647bb84c70692188c1ea837b209206941c682dd1db218fc4338709099a01ec25488fd11d604241c287f1086a061c3ae8377043e09fc13c407b9fea3ab460d8dc5206e1bdc35a8e4d09b213944508f6d02f23efc7ec8fed0d7a1a54828906101be4174826903d068e038c0fc40579b8a305404080a1183639846108121017211ac6ec8bad00f60e0402b8fb507963ddc6e280ff1836398473482150262305431180f3058604a475683d7094a042c10c84c706920f5430382dd1db218fc4338709099a0324254800d212a034a064c3d51f6a0f2c7bb8dc501fe306c7308e69042a04c460a862301e60b0c0948ead07ae12940858219098e0d2416e8ed90c7e219c38484cd071a069430380c9212a034c08487f1030e1d7410f882480af305c44c87730aa6017c02b818281c70ddc2af40df87720664133827a81a73fd460a86231f6a306c73083d51d5a371481b86f70d6a393427288a11eda05e47df8fd91fda1af483485d8819323f44758bad002e2a540f18389023e07ea05ccc1b0fc61074097407b98362f1c47e87e311d62eb452789ad01ce078c0958197024a1e04088834f12c214ec03d80a791d6293c48c894f06ed028660f8380804b009460b409d8c96306c3f18649081622cc34486990a4e1dc419c85d7102a1a8c11785fc81371aac0dd408d912622bc417845c8103020460b87731132017c59c8c2111d62eb425a8c150b8a13b400b804b0a0e1ce455f40879b8a044c60a8623023618fc16c8ed881033084475856d10562cec25a83850702307c22a8c1509da005c02580810a0e139c15e8182810301ec013889480af1a2c02b8a110f25015e34589b30871012e610868b08ca2222021c04b0086000425a8146808730840258043096a015c53080870b8a0f6c374865f03660e0421880810af22cec2e284b509da0acc00b806b0e721ee4475868310ba0b32040c04b096a0f6c1c5838d1842306c29080e280af015c06482290fc61fbc39382e31835015e0d980c88097015c3658dd9009a1b5c7fa809d0d9e1b4c06d8c2114c2010c03480810dee23ac5d6853b182e393435d80fd0262012c41f8ed920d20e040ae81f10716029c1c2804500c61f8c126880906f2023429d816d178e06f41f78526811b3f2c7da83348103015c000838b071a072a02bc0430136306c3f181b301423084530808711360204660840b00ae1bdc4758079182e062c17c88f3043a287c512838506ee107c1e9838116762cbc59a81cf0a8608245a6861f02a604ea02bc0a1010230845308cc10136102c0218c1b0fc6021c1bb83810952034c60d87e314c2021c349805701720232069cc17071604241c2838d0a8618340e540b98e0a0ce2040c04301363084530808701721bdc5d680df0102034c38b810081bf026c60d87e30086226c1278385184202e437b8c170136306c03c8481014229840438069060603942f48377020502e624080a10136306c3f18c2114c2021c349804306ee037c02b80ef017214b2077cc1b0fc6298434985b100ae032c0a283850d6e03bc2f940df8952010c04d8c1b0fc606cc6108a61113601a460b8455071a0e2c0a484a907b6037c3c5820b037e0ff416a82df0c2a05442fb4149888e02f40e540ef81560ce2040c08104b6052206fc30301ca03ba050cc1f0701026e61080e30666026c28a850a813730840d380df14c2021c3aa80e303621bdc60b889b03562eb447583db0b921a4c3b683fd03b2151c29381c715361aec28885410b5a1c3c1ce8b35125a073c00288f3043a289404d861f04022d340508680838f0f6c2be40e3975a23ac5308693002e0e1a046ca61011a17cc1c240df87b63084021889b00d2057403880df01c616c41c98585020217520deca9900c9069e60f83808293052454c81a682071934055810282930204116852707761b7c3d2876b034d040e60d80430fc609541d68833113606ac03485d3000a239c479821d0402040c0b081f7165e2cd41898bc50cde0e040a4854281a7306c3f180d283771a0c0c140d3906620ec069415d890205720d5c1bd034a0312053c0a71835068673081c6832f306c5e38516830b179c176416180d2061c0fe415d86161812053c30b014d03ce08d86330fad020e0b28160808701a40e4804304521f8c3f78c1b0106195c0c281bb096a0b6a041c0430fc603cc730804d1cd208544358ed90356075440487ef212a306c43487ed0fd608a40e4806902ba30842e483db055e1d5c2cd8a9b097a16bc05388eb080a22e4458864b20d21444041816d073e0e041bb8ff51f961e7a0aecc1f0701056e49c829b0869053e4758572827b16fc243840280b33dac02c412f8c961e8207bc7d70ef503d60448085081103ce3928dd8814f120460d87e107fe1812021c725008501660b9819680870e140218c208097307c1c0404380d20724021805901ee012c81b84810f86029c60b80f30c0e3764730804d1cd2085472688430fae0ddc7b1800b027a128c43b8ed9064e056c437887320d23fd444d80bd14c2021c4759095029e0f5c3db807907fa098c11683bb17ce2f8c0ab810302ba1b1415480f506f641244ab896512c204bc409415d818604b207bc0f70dd9053e03481c90902) (ReplayFast.packedGroup 6 0x23424083850196083c60d802b006a3084361804a80570f6c012801b011a2f8439d84630196120423a8c21182e06942a784a908aa159c01d84eb02660794015408d9842306c00d81ee80eb29e42f6406d949e084a00dcc2100361bdc25483db0ca608d428e850a80b73dac019401b821a006a01ec0790ebd006e6108377004a006c19985150a15006e1c2801b004a0e041ed803d182e06941c6802700b61c5c1c9405b983622cc3f1840b183e23ac19e85d70a2e07044a8894f166a2cbc33a86a506ae1be404c8629015a2a0c53888f9011a19bc1a086a3014d00f61c5838d0395006e01283db003630841eb802500b60dec81b90691db2393433681291bb203f409884a306ee3d8c193848101960f6c1c6862320924254013803d004a016c1bb802706f640dc8348ed91c9a19b40948dd901fa04c42518f63064e188c8248c170c0e42547e583810046307c7bb80450796131c404873f11463ed43848fd7099e01b47da83cb070a3d8c33680fd026204a476c8079049a0de40d0809280db371408d863f1ed600cc7df8e6100d900f67fa83810c2e0e141c58fb500ea371408d88130eea00f428f80fb10b5006e60d830b003501d660f80251db23f2c03c824d020e0de43ba81af0669016e24080cb07b6305c0d284a90a9e067422a83a50ace15c40a186b7020a029409981670a1500960128c21182a031a01fcbad0f1a149c29e4031982a226c3498a6100f21b32012c10d06ee120460a803f18361f84054830b0b9200c401285b1184100fe012848107b6305402d8385007d016e01285b1184100961ed805b20d20f6c1c0802507160e340e54025a06e009419985c90b022214135859a80b7306c054830b0b921ca414a825d0b3500961bd83d71db23d8c6e180ff02523934089813109460c9c60b86072092009484a8ff510261f5c73083c880631b2c06d80310f920f442c083ec807f154c02d402b8406079c03a802b007d027604e8c1e804b00943d98c20804b305436b889b14aa30841a18693089e02e46108c15004a23ac08a4025982e153c2548381183e06943d18631004a062460d40b9982a30843498a55017203b40618526804b305c2a78c150dae308444d86930eda29542278263034a308444d82510ed62a6403b802481273f2c16184a31012086426383490e7e1c247eb84cf01261a6c7c080231091031e00b87608173305461087f70d2606f436a40a7837a060a030cfcb09f601847eb40719f96133c7eb8fb500b101860bd823f030100f61ed85c900e21bfc030803c814302a424086c8813b0be43a7818a81273f2c7df84fb059502067bb8c1f10ce0202044c9c10a1d00fe01f8200810b3b140fa8ec281030f2c384407b8ada128422a40698efe044a00fc01f0af1015e283834a80530d2402c84cd0d6a134a012cc17175a1e4c0e786910412105c0c5401f80d2007c0128381183e19240388c14804b007c6108081182a01a40128381183e015c60a8c21003e01ec0408c151842007c0128381183e23f4034838d005212a41f4819d0e5e16e408484f1030e0c2c065816103e611dc10185f680f7305c37b82c50cf9015e7e580710c9602147308c1500e20e3402b819f0471015e7da8dc501fe04a47348607100604c42518c1504763b640d28ff511d62eb437b8e4d07921f5c16188090432015c54d800d0d760ddc84a837920d20cd202bc3db11d62eb41578585002e000454a806b0fb6057c02b86910a4a1efc21c818314be031c1f9876b00f5021660b87550ded01ee449880c80af1aec60f852705f2047c1c28612805330540348071183e048447e88eb175a192c150812f0a760b343b580d9037a144459a8469059e149c348869f074624ac49c86f9169a18441d7884b032500966108025182a007c2e4806900e20f6c1c681770b2a14541c94025983e0e0200fcc2111d6007c0498085004e0ddc044401f9836308460a809d182a009400f83811eee020460d8ff51f9602841e583d71d5a30844758bad2092371407f86071f6a00a40408c210142009400f83810796306c3f18ead0816192c4598e6100ae12a440a8109070a1a9202bcdc501fe181c73488030262149c60a83811eee3fd409483d7094a0dec82490370dee06f4726906906ee0f247b187d70096425421682dd1db100a66ec80290c460ddc01382dd10063d8c76c813100c60114263810b06921cfc3848fd709a2015c2548815021201ec253409d982e22643b986f70aa6017c254804b094d02261c2894e80f7005c54a85fb0f0d015e7b18f771d5a306c1bd90370dee1ad472684d9023618fc7b58f810d361c5435e869520a2418406f905d209a40f41a382410abe3984450404b8702005c035804b0305007e0508c1b184212ac232807b1b8a03fc0508c21010239847348607100604c402290691f6a305401283811eee306c41e90951f960f2c0948ead07ae12941bd904900d20f6c1c6801f013a019402b401f9bb211ac31180cb06ee120416e80f302163d8c76c821902d61cfc31f83490e123dac7eb8f8109a21a6c7df806d095206741d2881108aa0e2c2e08567026e1ea40f6801e80f7305c03e870680db3ab460d90370dee0964726806c80cb12a408440578956306c205864b0c4e149c0c1853b00c900960508c210102371407f8c15024239847348fb5017237642358623042a))) (q (q (ReplayFast.packedGroup 6 0x1a408940778b5e1b1a033c75306f6019a037c8fd14e61aca033c4d900cd01a631987f280cf010c830827b077e0102032cf77183e0f2c2634063850e136a02fc69509b5016e7ec8fee80ab3f5c267404b8252128a022c49f0945010e84a83ce8083425424a403f95360992010c021182d00ee2b5803a80230044050403d8bda307a01cc1a9184100de11980dc806708cc06b402f80ce0342014c8b30d9600b2012c21108be1b0a00fcf6300b5006e730884280170e34005886506ee00a40058c2111d60e340d28bad0616032c00383850702160460f801f024223f4025850b05a6063c0518483012a006c0128c208037006c018867502b6160c40789ff0745006e017831d021217bc0a7801b00de0aba017c49114fe13e407d8134805330840058c170eaa1bda012c6f700160b1433e401b983e246c18782f90049002e1c08c21000e0e140058a150d22009c076400b9836001c610801f007200fc01788eb006e0ddc7b1800b000e306c5e38c1f11fa00e40d28c21003e00fc00d84a915522acc3d7401ba06e0ddc7b190691672076c7309049005e07bc84a837b07aa3fd4014400b9fea0f5c7568c1f1cc2002c25290490796181c0f7909506f63ddc1ea803d1b8a03fc73488030262011426084c71f6a0d2400d8c1f0dee0bc4254852702121eec2f0401b9c9a0f243eb801b011a00d47b5803300823efc7ec90690fb2019481b4041983e1fc41fd8781013900de5d689ad149e171c5e38c1f01ce047401b86e7082e14ec0784029983e0f2c7bb8c1b07ae3ab400584a51c9a19b409880450982131c3038fb5037237141e487d700360234014403f91d6069460f88fd01962eb40f0856d096a0ddc1c2845900aa114c1fd803f0712285434889b5053603b201fc455007d00e60038c1f1842306c60b88990ee6154c090805f0082060c154868b0b161bb2017c381000e00bc6108c1b0fc6007c01c83770372371460f812111d63ed447e8bad0196188c5e38ff5070a0e348348063032e0fbc021824b060e0a8c53e8a6f169601a40ac829b012601e42de872715aa2b9c08f4069983625444a781570c5219bc04986a70619018e60f83cb1eee306c1eb8ead000e398400584a51ec603fc73480690262011426084c70692048400f83d510de216443b88b310e61edc76c8dd908d6027c0c1880901e601f429a80350c7e181c72680bd099a3dac45090950066157c1b64039800e00bc610801f1f6a188c7fa8377037200e46e28007183e04847b18c1b03c23ddc00f83d51d5a21bc42c8877116621cc3db8ed91cc2376404f804d1cd208540988063008a202401a862b02da05ac03e85350692181c72680bd099a021c27288a1212a3dac3a5855f1f7e13cc0fc8fd91fde03ac1a38499050e41a403d848e8073306c3f18bc707de065c60f8043049623ac1c28039085629f45378b4b15ea024c59a8a5f015d015656b811e8087306c5e381970c8500e660d8bc7032e0fbc02a402f949228ec5ef8a3514822f6452283811836001c00f8bc70fc6307c47e8043060e0c740a5898b011200bc03b8a9b069e1e0401b86a100720ca203bcc1b000e007c60f88fd0b060ddc0d2803108aa308447e8bc700fe2eb447580e70d66053c2f782308087307c47e8c1b178e01fc3f18c1711321dcc59c855300be020c29c809b0d4e0ddc092860e805f001c1838c1f183623f40a580770b0604f441584410a92155460f88fd18362f1c3f18307063a00bc57a81ff05da11bc0cd81c90156195200fc043003d024e60d87e30309023631f872905ba3b62044cb0915aa07fa01bcc1f14e6246401b40299ed600cc0144083983e263c07a843280f31f8c60b8b390ee62264178863711c2102423f87dd06e21a9c4264077978e1f8c45986a9081603e41d5866e809708f404140418956039c0c140398162306a016c6490e5a141200dcc1b1d5a0f5c0b74007803612a400386f71841001e003801b097e12f40708c16803700b400d86f7184100c659d853e805b001c60b80e5000e06dc18182d68037006c00381b7005a0bfc294402d800e00b443188811842006c60d87b70702307c0188377017a012c013891b0d8500c627f8006805b001c0168221003500b66108007183607bc27f402b8a8a159c29f40258c52253200dcc151136001c00d883f10fe031200dc0070036039461085b10ade305a00dc007182a226c00d883f10fe031200dcc1b182a0e141c08377183e308403c85b10d26298447583fd182e03b408480c3025a00c403d8aa900ed001e1bb8c21000e00ac3aa86f6800f308400d80390056009405480cb0902172400b83db000e01042c0802c807300ac012838b182e069401c871e806b3d8c60f8f7707960faa015c01b183600ac0468c21006a02241c08c1f0bb604fa046cc2100361fbc60d802b116618345df8089011a006c0128c17034a153c00b800d0a7e0742046ca9503de23ac5ee8bd70fb60e0460f82bd038200ec3db818308ce1b6c325810f060e0c8c40c8a711126115c618403b90be02f2015c377005600ec37b8c20807730840158c1b003607bc5bc8007804a006c41e848107b60e1439d84630702307c0f780cb041e11d454a8b9b11d61aec3ed8bd717ba305c0d287f707b21efc00f834b001a214c17c86750a7e0f4c15185670ae2109410b800704a500ae1ed80250036) (ReplayFast.packedGroup 6 0x41bb8381183e308400286f1002212fc00e4005834a2254218806f00a61e0400287f115361e8a008c28b0aa100060118c1b0002015c1c68579148a28d45208003088a069421e8011097611642858c21008e146a008c381183e10f400180cb05ce069400e8013097e1e543638187184216bc3f888eb09ee1e8c00886d880b3024403b84f680af015c610811d183e0e0202bc6e50dce000c1c6836f03220b4c00ec5790a16024400e400180022f84610811d0702307a010cc1f07963ddc7b18fcb0e7e01e401040558b5e1544060831a80932ce403640478092011c2b4403d870a00f2028c017152a00f2027c08f182d00c601882d91831012e59c86f511761dbc0eb400b801600c2021cbe1084d00f65cc8b3911d60d2a005c03d00163072001c00306ed00fe02c86090bca1e3c35e8fd30cd20a443f28063005200b4020827a807b30640db800b059100ee41b825700b500e63588089030500c60018376803f03dc12f81d302a9006600c8713003d00be07f8069183100b6830874c805341a402140219146015200fc17d00a900660be84cc8023045c60a400f800617c424985091676144a004c00f0021001e0278064800b2f1c00c40038af2001460a81b9000500160018c19000e0c82001c00301260e0460c81a50976142c0c784b5071a0b4c2b6803100f60e1460f8c15184223ac530885d0516051c61088eb002e015a001c0030702307c1e58f771ec6370c07f8e990096033460a8c210106393408983c10982131c750800902ea1cfc4518eaf1d6e306c1b08093183200b47da8ed9006a1bec00f8fbf010e3fd401140038702307c6108005182a00240498c19183617241ed8017034a29843a3888f030e00841128003040a01741b387bf038500864758bbd0d0a1944141838480130e0460f8dc3182a3084041809301323064002800900420e0460f8c21000a024c04c80090ca640dc0148fcb07963ddc7b18dc301fe3a6402580cd182a020c7268113078213042638ea11832181c834883f1db2202439f88a31f6a00d402a802f15360abc7568e61079208ac7b5801f00c23efc1408fd300ce167404e8420805f0e0460f83cb1eee3d8c6e180ff1d32012c0668c151842020c72681130782130426380930132306441f8ed910121cfc45180291f96001400489191f6a00d402a8a79007a194c81b83db1d42069430390691cc20f241158f6b003e01847df82811fa6019c2ce84211fbe3f84217842906f206542af8a2d04021e0400c805d011a175c7568595111e0d9c01f4021983e0f2c7bb8f6301fe3a6402580cd1c9a044c1e084c1098e3a8441f8ed910121cfc45180211cc20f22016c2af066612f40744009916630640d28c15183e020c53088eb0d962a545cc808100d6002405f81ef177e1fec01d84af0f32060c3c1835b005e2c2c5838b0900a22ac4262832b112e159431a831f0f2e1bf432840298702307c610800501320f2c7bb8f631b8603fc74c804b019a30540418e4d02260f0426084c71d42024c60c86071cc20f24042873f114600a45e386a9183e22cc365802d14fe23f41ed84cb135a20f41d389190d0a0bf42f58a0f14261e0400c813b153620e41578344805300845e38a95003200a2010cff50c0e3d8c41f8ed90456007c03e80871f6a3efa00ccb0d0ec500160498c15184229841c6838b1832001400c84bf072616f41ff8395012a00e41c583ff072a025404b8c2111d612042e480cf004611442bd807f014220a200cc38b071a02ec28582d307fe0e5404a80390a4100167da83811eee307c1e58dc301fe3a640258f630126026460c883f1db20c9c2638349019a305461083850d72393408983c110121cfc0d2860711d60a0c1c5838d20d2306c75680051ed6007c7df809b097e12a429883930b7a0ffc81b8073012e3f2c03880610902216c0528fd30502025435b803900ce167421481950032008204dcfb50702305461083850d7239340498099183220fc76c8ead000a007c7df8f631ed6306c7bb8c1f0796370c07f8e9900960c9c2638349019a044c1e088090e7e069430388eb05060e2c1c68a611bb241a41ed8851013e30844758a95002e026c3df81090cea0e0a04fc8ad206e01cc7e5807100c23f4c140809f00cd028650083a28073308400b8038813f167421081950abe053413e808c813b02342af409b98422a5400b889c80e730841ea8fb51b8603fc74c804b1ec60c9c0b58349206e305453088eb1bb2307c01a8083099a3934730800500e6007c2af8fbf09e620dc2ce828100ce2a5400b8b99010207bc3ed835917ba02f444b81e8813306b404940879ed605cc834808707aa01c403086530d7a0a4481b80668127305460b8c210106307c1c04087a0d2133441b86bd0522019c3299036805329fc47e89b100520b3c17e407f861602a4008826f07a1001674c8dd901fa3a8475b8dc300fe1bec0aa80050f12053409340859d321dec043407f81fa3a846e18c151d6e1bec0aa808500fd012e066804a811b3a642178429011a0832039ce991b860f243ea80731829023604286dd0ce5019e82480668113048c24540878562088c0b1408197ae101203ecfb50101014660b805102e22acc0e6863d065501ce2bf807300f9020e4758b39110501fe1db812680fb3a64274841b016d01e67da803480df26b45e3806e80d3)) (q (ReplayFast.packedGroup 5 0x3b647b18327098e000c0008ff5182e393430380fd0782202401a873f002a007c30480190f1e1ad401d86bd00be00a401687530046412200acdd9003500260c6802b002a0f9c004850a8083063401f85db182e0f6c0d280030002032c39d838b08ee1c5c231850d18421fd41c9850b002e00e600681650b821bbc0274029807200a2004c4b30012147201fc49d0005003e00183db0012003a01cc03904f500f67308c1900163a640a0403980120102000c009000100ce004803e80530024014402b8012072a011c0090219005e00487c680230024363400d867a00261c08c2100060f6c60c800d0046004460d8c1f0902002460c800b0b5612a438b8011183600c460e87fb177e142c2318579036a05a43d681a30bfe09c40c385c10056032c60d81430f620ab42378473015622cc35b400d8046298c60c8717002e2e641bb800d11d6142c1ec87bf070a15e40da8051152a305c42982e70601008e60c80111836307c00486ec803b1bb41c282c08023000c00e8c1700462a54008401d80060f6c00e850b0122120a00ec03302fe3062008cc21002e1bb41bb8755042200f2004c00100861b840f78c20800324641ed849d001200043298578800328c40008c1706ee308447586c30096048c2d785530be900262bc8001182e30841c0891907b6194c59c80091842194c4758001182e2ce425583db093a154c00888eb0002305c52789190b5e0ddc02540118b2e2a6c25e84bf060a0354008818d00b2216a008c49d0022000460b803906ee0122004cc1b0b92003c2be832f0af6002454d805500ea0cc2008c011183e0e02008c031183a008c60d86e700221ac42558c208023004460f8380802330840188c1d0dce1b9429d8031183a000460b86e51486196c343856b09ae0d32000c0010dc23062000c0011831003e28a88bc8003000c0d282e707b6000461088eb070a0ddc1c6838b087a008c22485790702072c0028c1b0f8e307c52784ab003a003c05586a30116142c1c9819102ca0cf442881830b82012c02782070602050c0e283b30231003e6108377149e0e0460f83db000215e43e38023183610f4002838d0716072c1c2800311d60b9c0d286710e2e142c1c9879502ca003c19e8851030e175c2e0804b0cfe013c00883650dde132c1fa401d86ee293c1c08c1f0af21f1c21e8005071a0e2c0e58449070a000c47581a50e2e142c1c9879502ca0cf442885c10096013c10381df03ba1ea2008ca4f008e0f4c59a8364800b15543014001800a306c11385c907da001460d8001000630842e483db0a560e040bb8c1e800b20f461040018046306c0018057148228d45228579088a) (q (ReplayFast.packedGroup 3 0xc00c8377000600041ed838d00160e2c0158385001200fc0078c1b0aa600340c188e10bbe2ce429d861b06f63ab42bc83811eee008c8248f6307963fd40188ed91d32004c01b801118423ed433985af010613f43c68dc51f961a74730803d0f9e00bc40480070029006638b850a802b174401086fb00650036001800107b60e341c5802b1672003c2bc838506ee00fc0c7850b072614cc008800d0b5e30842eb88eb0bbe1bd409c876f0846061c013801d0c1e02d405987e90cfd002600180410196000448d837b001240dc1ed838106ee30847da8015004a1204228401587963ddc0058e991bb2013406680450062) (ReplayFast.packedGroup 1 0x30640008381183d00061ed8007184215e400180cb000211dc60b838d000a069400b8717004e0e4c01c850a800b000c2318004800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a000002000000040000000000004080800089008000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a000002000000040000000000004080800089008000020000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a000002000000040000000000004080800089008000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 75, 84, 87, 91, 107, 115, 122, 174, 205, 229, 231, 234] 0x4a000002000000040000000000004080800089008000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
