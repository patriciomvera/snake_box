import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x138840))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb2d5e2ba)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd259d338)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101c7)) (.fork (leaf 0xd619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4b81f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c64869)) (.fork (leaf 0x106a0b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc357f2fc)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622a452889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdfdb824c)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631c61883)) (.fork (leaf 0x1021842f851) (leaf 0x12c828))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17627c4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc39837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xde19c31847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x128820)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6d66234)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d232462889)) (.fork (leaf 0x107163) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x102a03) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758723e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14227c4e89b)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca35462845)) (.fork (leaf 0xce19431823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x12622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xced96242)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe7dc8250)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722644a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc2a835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb4d62234)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x11e23445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd45a1246)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac31823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625449883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe0dba24c)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbdd742e6)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x2022043f861) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x121892)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x116a2b)) (.fork (leaf 0x1e61d439853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c638a7)) (.fork (leaf 0x102175) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba15426845)) (.fork (leaf 0x1131a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x114a27)) (.fork (leaf 0x13a2444688b) (leaf 0x141852))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xea19431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021f42e83d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x120810)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c43786d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc578a7)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x102159) (leaf 0xe3dc024e)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x79072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11e80c)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239434865)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12681c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x15a29416825)) (.fork (leaf 0x14e29451883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd0d9a244)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb0d5a2b2)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe95cb252)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b22644b889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11a804)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10613f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123816)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021e43b839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe05b924c)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x12589a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1121d1)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x2022043f87d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcbd9031e)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe5dc4250)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19626c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d236464889)) (.fork (leaf 0xea1b432863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63b47586b)) (.fork (leaf 0x1021f43a85d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc7d8830e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x10a16f) (leaf 0x114621440))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394568a5)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf24e)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1111c5)) (.fork (leaf 0xd619431843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x102145) (leaf 0x20238440861)) (.fork (leaf 0x10d1a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x11018f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x122814)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x129822)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfe17c2d857) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722844c889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235462895)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15623445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3246)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1a232462889)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021e434839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be35c4f897)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a626c49883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12781e)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7)) (.fork (leaf 0x17a2844e895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33857) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d88a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x20220438861) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcdd94242)) (leaf 0x1171b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe75c7250)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1121cb)) (.fork (leaf 0x1ca19431845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc9d8c240)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437831) (leaf 0x115623444))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c5b8a7)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe45c124e)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac33863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdf5b724c)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1141d3)) (.fork (leaf 0xde1b435863) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629c51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da394628a5)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x115197) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x112a23)) (.fork (leaf 0x1722644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb355f2bc)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd2d9e33a)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1111c7)) (.fork (leaf 0xe619c31843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f88f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e43b875) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc3d802fe)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722a452889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224446889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdfdb836e)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a631c61883)) (.fork (leaf 0x1021842e859) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12581a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xde19c31827) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xcb58f240)) (leaf 0x3643c85d0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac5d8ab)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 7 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0xbe16c2781f) (leaf 0x12b826))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b806)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19623c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc758730c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646a859)) (.fork (leaf 0x108a0f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe61ac32863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x5b036)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc05792f0)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1b235c2c857)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdcdb2362)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635469853)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1422741081d)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcf597242)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22644a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ea1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb5563234)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc738af)) (.fork (leaf 0x13623445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd4da2246)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232463889)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4b88f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11f88e)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16625c49883) (leaf 0x145683504))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe0dba372)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x85)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d80a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c69857)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043e879) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcd593242)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61dc39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe6dc6250)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18e31461883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023f47d8dd)) (.fork (leaf 0x13e2744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x108175) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda19426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2444688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10f1cb)) (.fork (leaf 0xca18c22825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120890)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c437851) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c578a7)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xe3dc037e)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c72869)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11e88c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e634c59873)) (.fork (leaf 0x16224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdedb624c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x10f1d3)) (.fork (leaf 0xf21a432829) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1941a825)) (.fork (leaf 0x16629451883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd159b244)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb155b2b4)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe9dcc252)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc217c2d857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb4561234)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123896)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23646b8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722c454889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe05b9370)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c470881)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbd5732e4)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1942682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63d479873)) (.fork (leaf 0x10e18d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x2022043f879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x121812)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61d439863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x202304588a1)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3a473867)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x20230440841)) (.fork (leaf 0x10e1a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba1340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021f43685d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc8589310)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0x10c16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe35bf37c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619431823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc157b2f4)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae12423843) (leaf 0xea1cc32863)) (.fork (leaf 0x1111a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdd5b3364)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14624c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x122894)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239462865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1298a2)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b22844c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6565234)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac738af)) (.fork (leaf 0x19623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0x101163) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc6d8623e)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee35c5b897)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe25bd24e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x87)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbf57723a)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e23c4580f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdc5b1360)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x20220430841) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xce595242)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3946a8c5)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a631461883)) (.fork (leaf 0x10aa13) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762744d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de39c63867)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0x133836))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1131cb)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622bc568ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe45c1380)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10d1c7)) (.fork (leaf 0xd619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4b88f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc357f23c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdf5b736c)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1181d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1662ac51883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd1d9c336)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da39462865)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb255d2b8)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13225c4a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeadce252)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d644fa879086630cc451a44bf8eb212da172c2e505be0a3a25bca3313ee1e42258ca3301fe083224dc29b0d0e1b643404499877a0ee41494493830e28c2247c52f09dd121e2998a01146511d645f8474890b0ffc1f4848186e20dcc147447d84da225c23ac8c3052911ce548877c88e314c4277446f905e24dc481446d90ce21ac148436d89de0d761b6836b051d09b651b889304da225a1acc35d06b20a3a231c36106be0a3a230c337067a0a4a22fcebd1d990c961928d1a88bb0c9468c445b864a345a22cc3251a29113e1928d12859b0b34616444b859a30aa21ec2cd185110ae1668c26884f0b3461242d185a2307a212c2d11839108e1688c1a88430b4460c441f85a2305a16ac2d51801100e16a8bfe87df0b545fe43dd85aa2fea1ecc2d517f10f5e0058bf087a70bec5cf43d185f62e721dac2fb17350eae17d8b9887370b5c5be42dd85ba2db21c9c2dd16d50bc61788b5e86330bc45ae42d3969e0c641698b4087070c6459e438194561a521beca2f0b650de651585a4809f28b4027437793ae178c3be435590e6103c1f3435186ce0a3a1a6c2c906510cae332866714890c9e6978d3105970b2c51a43259a1e000468842f7830628c216dca31009228d2017c30f005e0c5a16ccb7516ee01ee2f2807b146d02362fc808d14650b565fa829b17ed0b466098c15021b28c408686b114650b3e6018a79180904de617813718610b36610829f184505365f18be114e62ee2066c0cd1799002e0058bdd179a0afc00582f905f62f740a68b8f173e2ec400582fb05ae2f740a68bdf178a2f1c5dc8bad173a0c945c642bf974629c45d2414d979a2e145328b8680170c9c0a682fb17420be45c982f717060b745b982cf059a0b4416a82d9057e002c7658ec91605002e0058b10857f0afc58f42d985b22ca216ac2d5166d0b461688b46859b0b345ab42cf85b62d920a6c2fb05f20b5c16e82f1176a2edc5d28b9f171e2e445c38b7f16da2d7c19582d3059e2cfc5a08b3b165e0534596432b969e191c5a5432785f60be416b8bc917962ee418d8bb1173e2e44192cb7d16ea297c5bb431b97722e8c5358ba486330c64595829716590c661678b2e85f72e5414e8b9685f30b5c17b8b8085af0be417d82d705a60b3c5a88b5316962cfc5a08b3b165e052c59642fb85e22d8217cc2dd16dd0bde17b82f105b62d8a17bc2dd16e10bc65ac800316b50b765b3829916d10b6e16682d716a90b3616882cd16890b4616a82d116690b5616c82d5164d0b6616c82db1d923b1c58042db80162c3a16cc2bf16390b5e16682d316850b3616882cd16650b4616a82d116490b5616a82d71d8e3b1457f42d780162c3216ac2bf16350b4e16682cf16610b3616882cd16450b4616882d31d8a3b0c57e42d380162c2a168c2bf16310b3e1668b21059e0b447608ebf15f10b460058b06859f0afc58a42cd859a0b3c7618ec115f50b3e0058b08859b2c5c15fca2d1625002e5148b0480130024560800a856b002455f800a8567002455e800a855b002455d800a8553002455a800a800f002454b800a800b001452a8006853f00145298006853b00145288006800700145278006800300045268002853700045258002853300045248002852f00045238002852b28bc5158a40852728b45148a3e852328ac5178a3c851f28a45168a3a851b286c005428b940a002a142c99b001509fe476800a84eb2144003426d909e001a133c84d000d098e425800684a7211c003423f904a000a11cc821000508d640e800284031b2c00341ff8d8a001a0fec6c3000d07ee35e800683f31aec00341f38d72001a0f6c679000507ae308800683a7183c00341af8c12001a0d4c601000d068e2e680028343170c00341818b7e001a0bfc5bd000d05f62dd800682f316e400341778b6e001a0bac595000505ce2c9800282db1644001416b8b1e000a0b4c58d000505362c58002829716240014149800e161c0024139800e16140024131800e160c0024121800e1604002411f800e15fc002411d800e15f4002411b800615ec0004119800615dc0004117800615cc0004115801215b40054113801215a400541118012159c005410f8012159400541038ac2002207dc557001103ce2aa800881cb154c00440df8a9e002206ec54b0011036e2a4800881b3151c00440d78a8a002206ac5430011034e26e800881a3136c00440cf89b20022065c427001103262108008818f0b7400240c585b2001205dc2d7000902de16a800481570b4c00240a585a20012051c2cf000902861668004813f0a7c000409d853a000204dc29b0001026614c8000812f0a5c0004095852a0002049c28f0011024608f8004811f047400240818236001203fc117000901f608a800480df044c002406d81be0002035c0dd000101a606d800080cf0294002406381460012030c0a10009017e04f800480bb0274002405b8136001202cc0990009015e04b800480ab01bc000404d80da0002021c06b000100f603480008073018c002402f80c20012015c05f000900a602d8004804f0164002402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x160e14d813b020e03822a2c61d0b05150614c8540801300242a2428384ee0a0a1b7ca3906de11c2365c635159218ea127c24b150a093a364c15514ee055a27bc4f71471029e14e80a689eb13d451c44ef89de28e2363c4f714711b163cc8a328d871e5451946c18f2e28ca35fc7931465001e0038818870b0e1451b46bd8002209a156c2ad13411aee1598a068ab7001442b42b5856a156a309c29d0c251ae644a8a368d67043451786b28d63000415046af912e28da2e3c0030b8d10a614d80e0870f0e1c51b4389871228da1c6c38d146d0aa6154842887170e2c51b46ad853201c2354c297005906260c48a3082470a7c09144df855a137a0c2c1851461019600180648d030a6c3404207840e28ca104c2091465082e1058a328d4f0ad450e4333866628d2194c32914691a8e4e08a388cfb270c51c45d1801228922b1c9bd147113c64e28a3887df26fc51c43b589e228e2178c2990ba10afe0048562815b0fbc0568beb17c2198c5f140ad8cfa0ed45e682bf076a2f3433e80ad05e22efc5d383ab0c160b641c983190c820e0c59c8a5916750afe5dc8bbd057e0bc2056cba3015a2e92350c1b104e6095234dca3913ea1d642ea46998fd2178c31b4695946203fc0c7818c8d0f10dc14746418c822d321dac3b517a918463088e908cff1844747467d876a2f5a16cc2d916f1182e3058b888cf7065c5184679930e25ca33bca33011609f410246759cd6264473646739b060cfc6c24671996a1e9c65b466f9baa23146eb466d99ea09dc679466b9986331465a8cb719522a4c650466991a62912333c791146519961f38a6907e1193618b8a570625192e519853b010e0812323ca37093228dc1a983f9071918f605e82548317062c51843ed87da2a841f34627918222f4522448f891e28e22d3c53b0409165e1fa854b88120fc220ac13504b609421ebca330bee12da1eac4c1025612321e8c6d90dba0a421ddca150b4d09de13b880d14650ede130824a8737073c0e6828e868b104c20a832f8bee193a18dc54b14710bee09a824a85f30f544628a3685af0cbc51a42d58dd61bb414842d1852e165a167ca330d4a1e843ca42cd87760edc52140cd9b060d146c2400b859e191c16682d105ba304416a83d10736002c16b82f905f62fc45f08bf317460c6c0668ba517c6189c5bb40cd96fa2e440668ba517c618f45c340cd973e2e345ce8bb3178a03345ec439b87362eb41eb814d17810f461eb814d07a22f145ed800b17e5191e09b8c3a859f31346258647059e30f2323c2dd181a10942258403826e30e216ec4030c8e0ed45ed82dd07a22f1a323cbef076a2f545e68bed17c629d45f043b585ba2f0c5e0831b05e30b4c5d442dd85a60e6c5d742d3876a191c32582dd05e21904169464b85b22dea323c60b1715190651a8a311696012c5a446319a02001c681462f9a7a001469f462b9a960bb46a646299c06106c70246239cc212ac73146119d1a142c745460f9d5a0ad475743d39d6a002475b43d187362ecc1e9860b05f22e3a1cdc3d10c1e0b641cd460f8c162e32102c20514651836080818f031508c665a8231196d182e5c2808d170d061e5f08be30ce619b414a41839462060c03e81868c1328e44e987471385181600082e70c09181e504898112dd181615382a08c07177c3be457988020fe42bc86368c0321c42ed85d08bff0434046878f040917f630a8617052117ee4828aef120d17e64488a368bdf12ac01745e99466163c2f2c0870525175e6ea8dd7077e236c51b45d5947226f457a89c286a30d8c1a8420d841a28ca2e9c05700b2078a2e7c06700c2078a279c4f31471173651c89f3137902961d480a5075d172e09a849d02a9142e4ea850b147106a632981a90b93197414a45c5817a104c1f541b5836606d414745c393a227122e0c0bd07d516fe05182928b7b0ffc20086388b7729840f345b9825616de077818f02b116ce10980ef03d116c60da80708b5b1124223828e8b5728d420d83328b4b27442c9459f946e225c57788988353194c0d4864e8b2b11841884593912628da2c8c2130415163e102820900fe163610a82928b1719bc3388a448b1324e449a8933126e0a54334866b1489161e722893b1c8d161646b88dd0529088665a8221196d160e2ed86328b0301f4149457f9d2614fc74a457d94fa06222bdc4d9137915e62f08a36865b0cb451a457798d231fa2baccb5043232da2b9c65f0cc215322b8c89b146d15be41d82908adb1b5c2b5c6890d0115a673a82ad1ced159e547824a89b709c426d43bf9baa0efc6eb44d58fd613522b2c9c115da27122b0c3eb15560f9a2afcda71b79157670782a91c21154e74b85528ab30d941f34557955a13d22aac79b1465144e2898ea08aa7144c74f454f926a24cc522441b883628d22a6c9ed13ca29122a5c4f7151a13ba2a4c24d151609222a3ca3313ea1a943c982011261151650789ed101228922a1c6db142625ca2a0c6150ba114de34782948a6714240db84f28a3b142427945159462130424945139d360acc74e45118ec21d7c14844d990ee1362287c64f15a21942286c75d0eb60a42274caaf07d1137636d89728347068c14844db8392092226cc875052106360c68a3089ab1fec267c1bd049513263198ad10c6112fe25f8a32843732d410d8cb688fb11f451b44c39466) (ReplayFast.packedGroup 6 0x208e51987a10d8920863408290903f1e94522481d9b9a378240dcd1d0562347a40cc141049104a60238128858b0b143584817816a0ffc1f482eb05ce0e6a40ac1230525204e1e8896e90231cb4710880b101f38b4406ce3d1c990be617c829290171cd431485130dca100c2a9844a900f1e8c14a480384f6290a400c2f505de0e6a3fdcc9319511fde00082908feb176417841ff920207fc48447e78cb22b3432947e18cb617b432a47bd947206f43ddc5090769125e24b83d48f4f12b4246479b8bc61fcc3194799821a249a2efc65b0bbe18da2aac555146515e61ff865b0af11e5e277853114650ac641882b1146d081e1038a7d04111b1635286c48f2b05140a383508a6728e429885328f27274451c850b036e13ca3c8ca33042603fc2be46fb811a022c32746f784e209520f5c6f70df624020e9c1d303d6001a3c7c431085e0a3a0dac28f036a1e32057c0e9020e10a203ac367015e01d23c6c0e9024a10a23c5ca33042a1e0e04382068daf1b5c2b547818bc2196c31b477b8d220a5213ac90704ea24023bcc6db0fc515562f587a3033b155456e86c0833306640ce84988eef07140704775851e06d40704773926e24e414a477183261dbe01b86c88afb28cc1058a67041902ce518857d092500ce17480b300651a1e21a86868edb0a943584129806202cc09486a88ed70b1c35840f181e205623b4ca370a1201dc1c245338a6628e23b3ca390a0e07041da4765831e064c24c4763820a10a239fc44508860a3a39ec4a701ea1cee0a88a8102a516c60c78193052501d604480750b611ce601b819302ad050e51c89d107dd00ce01981430d51188631082f08e6f08e449346ef9bc2378c1df8dc91b5636d222cce1d1bf61162370cdd91bd51b7e6d88dca8dab36c46e246d39b12367a368cd5d1ae518c66ae8d788c5718c431546cf9976333a366ccbb19a91ade2138ca48d2f323c6524669991e32aa20fc41f18fd01160228c5a889f310462d4421808a31521c9cc4118a90c9e19386e11b150c9e19386df1ae90c9e19383930842113c6924327864e357a1c9c62307261b5467346238c221b4c66846118c1e1b4465e460f884e1b3c6534427884e1b346484427883e19a4640441f826e109c6354137808a107c62b404587b204dc621402d801e003414b804505ca00b22b6c29b0ebe15b22daca031069154650186b689a7285c2da4289942a1a5a143c289050d1146269845080a7134c02945198aa21462169c2d30ddd0c661698bd10632188c5f443d985a60f643078bd28ad315a430846e38dc61842373c5690dcd1cd637186e68e67390c72947319c82394a397ce431ca11cb67208e508e57388c71947299c4638c2393cdf308b91c966e98de68e4737446f347219ba6379238fcdd11bc91c766d38dbe8e3736a46de47199afe365238bcd811b291c566c08d968e2710f46b4462f8c5e35a2192ccdb06491c4666e83248dbb337436e470f9966331a386ccb1198d1c166598cc88e07321c64d46fd99123272005c00b18ed1bce0058c748ddf2f441ec42d38dde0b4c5d546ef974e2efa1e9cea507a5112e75183d2884b3a9475444039d463aa2056c0ad18bd0e0e0568c5c801702b40058c6085bb0e0c62240ad8dde100c2258425015a0b7460746ef87063122374c383188d0f4e75383d28a273a6428946119d121842373ce870c2119fe742867e8dcb3a0c33f45699cbe15a2371ce5d0ad1190672d86408c533964320460b9cae182a22ece0108b9116e6ff845a8abb37f42ae86291c1115762ae8e148dc335c436fc3271ab510f6695843c8c5f34b421e442b9a5210aa211cd27084518ae6918420864f113c315862f1a420c9c699462f8c5e3502315c62b1a9d0c9667783248dbb33c419243dd99da0f72336cceb07b90eae67483aa8c6333941c9444f8daa113c3188ce30cda33da318c6311a091b5666686d399721b4665186cf991a1b3663e866998ce109e629841f826e30fa1eccbe7063104de3118137084e107c6038be507b104de09b8c328c472f3c307cba717750b6659d82d888bf2ce416c43d388be0f4c3078eb287a70f4c75d445f88be188c3078eb08c470f4c75c45698ad239cc3118e688ad315a473e46418c8239c43118e668c8315a473d460b8c1639bc3118e648c1715a473c445d88ba18a4706445d8aba386222dc45b0c52382a22dc55d1c2d116622c86291c0d11662ae8e12887b10f422c83271a7511663178d48887b18ac6ab442b885610f41938d38887b18bc6a3442b8c563552211c42308560c9c69b442b8c5e3512211c62b1aa510862108423064e34d2211c62f1a8510863158d50864b0c94210866d19fd10863188d0c87bb11741ee866d19f90f763188d0a8757116c1d5866d19f50eae3188d08872711641c9866d19f10e4e3188d0687070e0c21e80ad1816108a1c1c137186d0c6618c842b08420f746044319826e30d216cc3ab0c160b641c98319070619022dfcdf9080237da150c001062e00bc2df82a08b1f163c519436d947214b41b6413d947214c41b640e1853604f408280e08c2b096c07a81e68baf37546eb85d70cd118061b4840f07d9170e14d843101d603822ddc2990c2a18022d9c21301de16ec2d9456b853615aa038c299011201c22d8c2990b6116462e18a388b1728cc07f85908b1324cc49a858b0b11))) (q (ReplayFast.packedGroup 6 0x20ce1588a2b1065113e315844e916322c451944a593e613c2250c4a50942290a51fc43f08820a3a51ec74d07dd28ee25684bd144128be51c85ad076928b606083e89453274451c4a27947221a44f986dc944b37bc22d46a9808e1aa2511c4a90569288612f82571485287e39f82c2943b28e443489d70e8e225250dc0c1051d286620883f0942f21a451c4a158ee61a444814a0f8d161a02503ca3304e204141064a05926e20e449446bd90ce20ec35e4a03918a0c5a4cac9d70e8e2652356c43908760a3a08cc0bf0d59045e08c81170e86225a374c6e90e51107e09b841f0aee212c627404b809628c2500c05700b2079248acddd0abb24546f6855c93f70e846e04207840e28ca4f8c06100ce079202ec05d00c607924f7c637158618e24f5c8050fc5279e3ab8755052126b604685f71359277602e89e68dc3277435346bd905a1af222cc6e108b1279e03181e28b9f03142e7829289eb28e41da8ab109e92676518814113392786375896c82b7056c52d815893ab0fe451b49cb8e8a17d43fa49c5825e04cc14749c38d2625fc48049c1818a0a4a4dec1e100be079a4d9ca33193e19c44d8cca9197d203e489880e8c1b183451849af832605722c6c2130b1926b60538215146526ae1ad850909f10d7e1af89a9854a0b7c16149a593a6233a335ccc50cd6327c65449a3946a0b5c54e832c934327cc2c84837946609cc10b852501160822188c853106e0a520d5c31315320c420d3c1a70356290a4cfc9131c59267626082f693372a641c449998bc20a524cbc759132b27dc4e349938bb620b41484991875e2a741d6498f900a199a4c5c9d112d526263f485e30c6526063a689d7138d25ae4818ad5121125963ac89f5138d258e46e877312c3000c1e482928b2b0b8c2ca495b90761af24acc9d3138d254e49d84de929727cc4e341a382ea08fc0d149499ada363c6ac86d0928727d42b141ad9472072423841a598c631940d281ad0525172632d85c89283054c0408154927f194c5658656927b078404781e4924b0aac18b404b809628d242ec61b0c6d20c607a8811806a04cc0a94189861a2a8c18a4101946204040c781888ceb0a7c14a45bf946e275c4184571946e15c435c445f8cea16fc70d8d931b4a363442e42dd88be31445188c3d10960b7462c8c6c901719d42df8e1b10211c9e33a880a8dc719d437146e98b7e1c9a22cce1b0b7e1162305c6750c1515762df855c8c57117c3744611903618aa211c81b08450b6622f82d90c223352215c81b08551c4e40d87128707117c1c1491f88be0b72022c2d908be0112056c45f01591ade22f82d90d6d183e22f82d90c1d0c9e16c845f10360c9c6cf442185b2117c210462388be0b64311491785b2117c3088cce883f117c16c841e826f117c16c813687b3117c16c83d8829b117c16c814c884f117c16c842719551c0e00587028dfb002c37e47358cea1cd22b4c6750ad11b9e33a86e68c8319d432046298cea18a2395ce1b0e551ca670d872888b716fc22d445d8b7e37d422e49159c36387a489ce1b1c4123f630e861f0521042608484288057054c0158158827f04ec09f828e91f7042c1054147828a051c14748f98e9a1d1c519827104a123de2ba8cc291e725e44be8a4491e3102c1f348ed91c21a9a475c86f10e20a42474c9f50dbb2744351462f996a08bc65b43c387860f2c52143dd903616fc70d8675146632842ba8697197e1b3466c83dd0dba10ac3178d650e3235ec2af8d910e3e36943938db90e5237343968de10e6a37bc289845b104e38842a98e2d0dca38f4726862891c7284c12748db85ce0bac14748d98eb228ca469cbe30cc62f82468cba30c362e92169ca371b5a0efc16948cf8ee6241a379c6f3052123361388250919320bc14a48c586720cec52142bd88c20af4199459b8b52166c16848bb946a19cc6c848b98ce63632459c5130dca154c41348b18d7e2b9433348af85d222ae1ff84e989d20faa379c9d1105a2402005c45f0de6002c4258c4e80170e0c005445f980603dc60242d988be00ec16c48279d560f4a054c0a904f2209a25cc13509721232018c133006103c60c780f09153101c1f948a3929a24ba44dc9f5138d21e643c892c91330b2420583b2912f0a44355849a806300c435441798caa05e43274895947227dc351489380f6178c1c54891958e18d2445c65f0cc229122f5c65b0bd61962418ca371062178c2c94571959215c2442c65b0bd6195225dc4bb091915062f8854090ff09e42a4487d8cbe1fbc31d42c385861ac2202c40511c628da43dc0350d51143e2fb850e90f3098c493487385e61996205866490bf274451b485d9b4620466dd8dcd1021208e51989f510451e762fb879c86870d0c14948578a5e13e240cc27110312156046820490a732d43d78cb6863331441c942d39b6a37246ee414d85a6053418c48519b1a213e6b08d768d1b1a341bbc7f306ed2136722894b1c8d212e631819718c921266ea83cf1bad211e7148e38908b100c2254843995221066458c92907f03d40f0483d8a0e13e241bccb50f6632da2c2cdd50b0a375a41ac6c103f6199a415c2f505de0a3a0e2c1c5038e0a3a414c1b903760a3a413c261024e0932412cdad1b690f5e4fb85f707ae07ec36048118e4a1bbc3938def0e52116c408481f811a0ea23cfc79f103d) (q (ReplayFast.packedGroup 6 0x11646880448d6f234457486b68c1f2344574860e88432344210462391a22ba4311491791a22ba448b414d91a205322bbcae90aed109e57488d1084d1c0e574870280172ba40058c871939144e2bf85128aa715fc2a94b2194ea368a58fcae919092c765748c82963729d46d2411991ae290c20383f08107020c03981188e1700ec3858152963309940c88158959f2b3c18b4b118fd21a6458886ca8d8f1aac49344fb947213ec28f86c6959f10145674b17882602f41f34b1591ae280a403c7a1100d00b601a802c9627178c3f486190b9218ec34c8b1180762c3e202830e961b03ac214432795d229d44688d6f064d22ce2bf86e711652c2e57488d11916183c36682d9161315d464f4b0781de056c04881e6960b03dc4814b039982322c34b4b0192fe1b6c4b74aff893228da57ecae911a21084425857695f7089c5214af98d9a0eaa578ca3913a628f246cc0eb094e054a20bc08f0af903f620b82be81c703f407184288dfb14b429d88d9147115fe2bf8e9313fe3a522bfc57f146519ae5748c850df90b36657866a833728e4509867c833306640cd82cc95df08bc115829295db06f4523412d825a28c2575c0eb0ec52ba663c81bf18f523de5198ca1195a23da573c0b507fe0fa2572ca3906ca14c455bca39156e13ba570c43b087226fa56fc321062d2af62988abc95b312ac56c41ab806e0cf40d54adb933e38f256cc4a715ab24dc4844ad18d9e1842567c03b0c652b2649b896a958f0ec453383b28f0714c43c149b1991615d464989b0958b141c0f34ac386ea0f9a33bc5310ced04de4688bcd11a604da560c58d04190f6646883d8951f32546548a8e957f28546bd4089851e02241d44abd88660d9441e4ab7956e13ca3a5c7490e960a42112c461044a23121ecc8d307b12a764df840b15392aee0a086f6932728dc2b889930b3d1a063758680957324ac578892c956b03dc07a890085f7096c0de82fa94af18e431b89ef007609ac0a948d787ee295a33ac3c911ae19d2559c3ab197e334a558c0910525292e0de8a4a854329e41504aaf80d60812556c1b104a12aae02d829294f30e14030838c875729e41d5461194f21842336ca790cd91c4653c8710864b29e4192432794f20c9a554c9c911152a9e34885c88ceb19d414942b7856e1ac2552c687092a123203ec07d00de0562551ca09141a222a550ce35087a38f439987270b0e393254fc271049113f627e850114dd0ad628082b480b70ecc02d83a88a7b14b429e867c953b0fe41a983f29533096c37b480f9472275c43486a28e3735846be8a970e2a369438d8db90e3e37343748de10e5a28944078726952f35f445d4a958c321fa43f148279b6a373c39286e90e5a1cd428988270aa61b943148e4d1c7a267c5128de10dde2a4e3378dc09083330c335867110812a46283852d06ca06f427c4a8f8aea32fa447c50305692236447888d12012a3653c8e350cd232fc66983ab1ac235dc6c68da31b6a37246ee855d087a38f439986970d9e184436886d30daa11647158e391c9e18a42b48513108a154c33f860b0687161c72440cd9b0636140668342951327444a5447d88fa28da52cc59d05212666002829488fb266423e48bf946e22fc52c4753842e084452147518ea21d4c1484a858d561a02541c747113511fe266847f12e529fe1b485628a0b142c282867c94f715f410985e894a32944561878094f333841358cde815b02b46288c5894eb366c1b48d98899b133451a4a7384b602f409a86a089c7142c271867c85730ae435844639472118c3dd4a71946204ac17b4a6f832a064452142f18bb60bc202ec2930b1a01e402e89f11402029a536c39b0d5a10a2535c3530816294a534cc3d089e31b4637884b189e0e4a2b3c0b504c2159c12646af88021aba529c2e114a5299612d882904951bde0d886f694c7201430c86548ef3284c40286190ef1298650982d5100a18643f14a5f8aba1e266ee8ddf0cde370436a47878f121e1a52ac07b0c750b4601d82d08fff17dc3ff85890a9e239449f47878d4a1e1c52a47ff8ffe197c32c42db85b60bda52cc82f0ae116be2d7832894af0ff45214a558b92196212ec25d016a092a529c3f907e11bd632e85c70d9627bc37a8889120122be05a88ae94a3178432d8638919327443b988cf13161a3c4644441887e11044df4a4f9c9219020cfc069137d066e0cd819f093116e612d85b8949b32d41158cb6871728dc1c58a61071925266c686731291292e1258a6d04a129264e88912948f28e428384f4902725fc409470f93b61aea382c70f0e0a32d465b8cad19422a4c64f4a41837a0952515c011002e0d441608a1f88160ea2489ca3907de2bac278481b81da160a395cbcd11a20532394c36311e1117622e872a8847117439443ab8756108a1c1c38318e102b60568c728e57244c395443d922638ba215c42b103610f46b54a1b8856359a50ac42b1ac9116e6f8845a937f02fc50d44cd899a28c24cac11f142923a600a8a1e8f2f097405a81410ded1d3e43489948dbb1b7451c460591d228e21ebc3d71465177630c87fd0cbe194a28bc74d14721d3c3a08796885f1d2c2ee8620815f0494057435f947227444df41c78a16145a08bc11b022d02c6221835e806302c40184071838e02fc1b38070858f10bc1b182c70c09269e28589a709e5) (ReplayFast.packedGroup 6 0x28c2455c9bf049511ee043820e868f0d74474828e8657363459040cb946a032c05a82e111550996195877283af0d1c3a941d1872615da0e1c1c103860a3a0d3c3650cc905c62d88b6f14dd05be4b0857e82a337546eb8b49079a0f140d3410392e22b8c4ba40cb9462040c6f48bb907b2032c0a88a3914261a6c519835f167e06fc51a84cb02e1054651c8a131719048e0e881d709e5037e0f18a7703c9037625585fa81970d9451a82e108160fc42ac8a3114ba032c0db853101ba28d420582e1063e0d9406f8a3505c2102c182833105822ea206fcb851555032e0818365146a0b8420583f107fa28c452e831f0ab2132c25a80cb146a0fdc1fe840b14ba0b84265851f14de037c160847a81bf0cc41828307024e1b22065c1230582016c1d983310b621184182830701de1b240a8816f04ca2ba406580de82470fdc1fe847a81bf037c0914bab87ee0ff446b8a6f04ca056a555c40b04b6049c5d485b705822aaa5d4c9bf01d2134223dc36514662bac0de89bf16ee03a453784d084d315dc64a4171946a102c52e82e1063e28cc2538b850b1a081c134808702e2162c149426981ea129c58c8a3508162974170831f14662e142c684b501ba081c0ad808704d20a4c58a80ff08f6048a5c6cc3d123e02b43358b1f14d22c7464c87050d3623dc3888ca1146628f44d88cd90cda10ac51a86731ade1c646ac8a151af6364458d871d0aea322c73f884b1caa2e3459085f518a20eac1c98b9f0d992e9e10380a50b192e9646b8b7297472f3446984269743175c2bf4b9f8aee1a5a5cec353093217925cdc40b14692e666ee8b979baa375c4248674971b38d4712858717192e5620780bd07d9040e12d8a31024e040c0d8827104a12c0e30582838cfe154a081cccb17720f645348b1d146630f448f80ad163e326464f8cad1082335c3368a31024e21fc4698bcd083e32545818cd30756286c3358705064a10ac72a8d6f1af61c5445d8b1b0e3a28d452e840b1bd238d46e085f514d60b8418f8b211b5636ec6da8dcd1b921c943778a2508ba040c51a8a6b1b560b8433984cb096a102c093887f199637a471a8365037a15641f882590b0e030405f88d70e5a147c1188c5105062dc471241039cfe2a342ae8ddd109216c426880f502052e4e2988b70972323cc4b94b8f9ac635da33ac8dd0ce922e61a983f0901735dc6e481f19b1a2c846da41ef83de07c41d446d3945626fa26bc8b916410a0e6b78dc1187a35642fa8b211b6a1bbc6e48a25133e38f472686290ad2144c42285530cfe182c7248e391c5215745918ddd0da621241e486d1034a0a0c30841039c4a161c40540938206133404944d184b6049c0ad40dd82ce037218fca3505760cdc19840dd946a29740c98163031e0c7c107808708c203741494287993e28cc5dc8bcd1706234c48b86cf0ce2322a141cb830d9d034e64a8b028127034c04984d105060a1c26b483184b620c2581cc9f136632a45814b8d9b8236ec5c045e587660ebc15d85e4971727444e34b8999a60eaa5c3c577192a32a25c2c037067a0c4a5c1cbb9179a234c35b4b819b9a1c9437786e916ff2894396899f1c7a2df67268b7b8c5222ca18fca35042a163423080dd85760cc2065c31f07660374065404f8096013a358c2c10d61032e0658a4281bb147c06e83b296f30b8446b88c506292dde28f84ff09e52c561708b1496eb016c2304a0385c2280a447c269111d280e46b888f14052dce18b8a5b06292dc6356883c96df147c02d4b6d8c4618425b5c42308b62036396899f101a1c9a31ec25b037a18f243fc0bd10fd292e12d8a4a96d328e43568a46964736dc6e48789164637725b3c6ab141d2bae5098b668d071a0c34f86808397072c5754a8393ae2a0a5b3c9d112c92d961b283ff016a0fca003c00714892d8e148842f8be610ba4c0ca1313e626025b0c6d10da51d163a1874505212d7e417890a947b28e44eb8a3c96bb0fac2b086ae96b71e442f44b598b422d5e32e86ca96ab09c451947798eb21de2238c36508e12d4e137825704a12d462e486ca85e31d5c1784065867a01920c0c1810c6d21460df875904b6092a2facd6f146a3564339885087d310141f4439b947214b43b5839b09dd0bc62fa82f08c7b09e431e4b4f860e1b225a6c4750bc2167a5a5c5db0be618825a4c84905260f266ea83c91bad2cd60e08b34951321a454448b99ade28d46b18d771171174647385d0949f393471c8a4f116525866ea8dd7109225842c24b478bb615025a2c11f02621a444674b43905e2b525a0c82f0b9111f645f847c967f14fc2988590967b20b42c94b3b905a15c259cccb515de32da59bcacd0cb10216042820c966b03a42144b3386ca0c6a598c5c90c6d1eee51c835b0f752cbe1a883e6965b1b2c01d8b0f961e18da478c36911e12cae19083ea96531d1c4fa86a2964f00044df4adf95be0fc2363c6c70521096612c826f04a12c9646b88a896470efc6d543439c6a38e41a146e58dca154a574c0d111ae0c5a068c0d111ae290c06483f0954328c42608a3494eb103c2e0471b852616c401b815c8aff29d42bf871a904f15fc4134a8d8afe2a82468c57f14ea2a3220fcae911a2107a1eeca750afe0f7222fca750afe117a405c57f10151c9e2bf87268da729d436942d991a22ba416c471d94ea1c722afca750abd)))) (q (q (ReplayFast.packedGroup 6 0x74464a82cd0e221c4c38c8007191619a42038cd90cda28546bd8d9116361c745188c510062032c72a8aeb146a19cc6b78d5919b219b450a8d7b1b222c6c5dc84b50996212c3378c3d11a615bc5da8bcc8adf37a47408c8b146a2c2c1d585f5164236ec5f087211bc2289422e8a8d101a15742538ddd111e072c1138c9f036e156a113ca350c4618445d98b7c83db1fb43f2854e839732d465b8231044e2c520cbca35094e12a452d8e25159e32d465b8231044e2de2003c0310c32001a0b1c1ed0d221aca003ca31146a058c5198007019600c417084cd0ade282c5088951032e1fa42f182e1052e05ac4c4887d0c76100446f854f0cba196c5b9833f064212141f88691039617ea0cbc197046a1a7c4f185891572242448584a703e60a1a34fc69908022dcc190836507e1065e2178a3505c20a443a5868b0d061a7c2c48197050d1a7e34c840116e60c841b283f08adf00c4065842f05c228c42668bc712e62c445c28287175e198414f89391572043434f888f0ade28cc0e482e1096a132c0b5898908022dcc23081d70f0515be148883b178a24ba0cbc4a70bf5058e0038a35019600c426687e90e821d0c2f182e1100a1f8c5258a0b1422058c0b5856f0b120d945e741638fd2178c4c4863b0802162432e865b16e62ae419f86a50909001e01887dd12ae00c437686eb025a2b8c51a80cb146212d426584cd15b21fa44f188ed13fa272c148883b046a1cdc4978ab50d4a24cc49a89370fa218f45f285d102c61fa440285d10b92134434c819711be001a56ccae5046a278c55a8a33036e0b8458989e3146606dc17084a715b2242449c85c904e21a642008b73067a0cdc5ad4b139622223c58c865d0cb62c543b982170a422ae4086827104152b9621782d4959f37a436683ab0bea2c846dd87210f3e1ba46f08b7e8adf27f44e5856f125d0a1e1708b130cba196c143848507f20cfc5b9479f97c228d20b1c8e50f3d0216519827d170a0c4c364833708c2058c2c68084955b161c1738e4d1d022dea0e5c373039529a61828b4e9497106c2098be48397120435681ca92932b3c18948b7997e2be22b3cba5151d151e6e7854683af075c2c6455b9d0237a45f085479bc2289422e8ae51019121623a87730ab60a52173c51115110b665098a88850f278c45f409385b20eaa018ca31024e00c404982870ace28ca049ca31024e024c138824c850f02d451c812710a21812126c25b1559024e0658031146628c40938a1d10fe35646658c3d123e02b43358b1f17720f645348b1d19321c141928713193e32b44208cd70cda28541108c8b192632a42038cd3075635846be8715152e2c6c38e825b1096395412680f509a2024c12881bf144d09366f48e7f199619bc7128c51050e184451a85f517662c846db8b7d1b76373c6ee87211bc2116c374880c806328c409382e704c202d41db824d039a073c0bd88db00621212173ca31024e0b9c1388bdc85cf35646658c3d123e02b43358b1f17720f645348b1d19321c1419287131462049c42580cb0cde133472a8a33193e27f4656884119ae19b450a825b14962f740de8be3044209dc6288167049638942fb80d3050e2ea40ad861b19a618441b882e701ee0eac6b1863112922a5c6be8b2116361c546dd871d0e422f9420d83f1146a37a420083f917c21ba46f08a25101a3a044e888b5113a22dc5e0846f125e151c35585e1166e1dcc2d4899297cb17dc4fe88850caa05e43b98ab9125e1a9441c85c897c7049c5ee80f502ce13425becdb716fa1b7a5f0cdcf16fa36d25efc27717b92d6e2988b5a97bb096c0de825097b717b43094b378b922cdc0d4483f8a0e20fa5eccde117af2894406ce351c4a161c4064bd58aee19a22e2c2e10b892f4e1ad8a5285530f0415449cf9412273c278480f8ea2203a5e8c4a70de52f3e1f683f1080221725e5c99f1c5238f471c8e4d1c9202e631480b897932ecc36f4bc7895611fa5e2c9f9178727a447948b7916e22d44934bc1913a28d435782e107e1156e41c882f0ab52efe17683f0977b29a458e4bbb9b1e2c825dbc2e10cc92ed61b28b94974b234465f4b8d971a0eca5beca6b1b552dd646d887a8e570b245ba40a98e560f640548bb8817315a430585130cfe10942a983d2805b02e40164acb94262592400c40b10021562167cacb059d2ade51c8365156d23463388ca08d9f1b3c30847f78fee26fa3bdc45d11a108865dc8c3d179a234c20f41cb824a072a10ec77b0bf5086e170821b044208745d247339472072455b421f8aba10f471e87330b0e2df210eccb5196e087c10e846096cf10f471e4b6588160b845b246cf973e1b3a3a1c74316cd2ece6ac8a351ade19cc5b04181830218ca049c16701252ec65188c511096183a5d7c5e30cbe1fbc59641d1987a28c4628884b03a10ede05a83b6948735dc195440781a615d465f43cd8b6229bc203805a878b37546eb83c5079a290a576caed14712cce51c852d166520460de8445088622aa3b7c4a710211dae66b866c82a305443b78b488ceb03041a8876a879f0f3c33a488f87fa223a562c0f515892eb616a8972971b016c4e0c03913812dbe6368b1c95d312ac4b9476b817e26fc46d876a81130d440444925866e2492524ca4914712aae172834694ef13fc27c4975850e1842474c0e90211032e0658a35098e) (q (ReplayFast.packedGroup 6 0x26fc53240a795a219c405340079542001a459c18f02b505a60b488ea9157096c4554801848a200240bc2ef0d610ede40b83b6915703d40ac488f8ef2156422289be90fb26fc478471d816a0ffc38e480b946a35bc3398a428c27178430942c385de0b0a212cd6110150c46188800316710f4e21283d28f7b112422387bc90b32be446880928d3b2a8434e47bd937e0bea1abc3570f790936138824c908b36d43778dc9084620345cc845a8ef728943bd46378fca18da387c9e90e1d206e50d8d7a890f27cc2438726901f234c5b647dd8a16274427a47cd905a256a3e2c741100e1df2225c50b13a20ed2201c40308951f0637486ef17ad1e7e4df812c8a3b0d5c28e479d93662e2238ec2e10e391e5e6c886b28ef30d943bc448f8902123a393c35b0a390c861708bd307f20c82389c12711991a763898a348a673a0435a87210dd21cb43938e4d1c7a267c5128de11b9e36d41b285331b550a1e6e786df050d1a163aa86850d3a1a023c1c74115291de629684ee8ea7049c5ee463d824e18f230ec6df14bd101e35a8b808697322c6498669080d08966e78de0814f322c3078ad11612029a0ebc7530696075a111c22504462312144cbb305110bc630e82f08ec332d465b823115f51cde09785d28ab3102c2ac471d96562dca389c007098e28c2190c32116e51c4612d8b3511550b0e1b882c28c270a5423a86128e17005c0098a6c8dc31fac3bc46838e921a0a36bc4310372206a215c71108550c96192842a8a271c4438944258a261092201c51308051b3658d871c8d6b2c6c6dd46b3963636e21c1c383163d02b60568b1e8cdb3364336469f98de2c7233fc9ff0a7e28ca33bc1b7172519ae1708a9c8c4729ec5194611901e28e22fac9cf1471174e0d988e88b9f2ddc51c456f965228e22b3c4ab0e15156e0db8abc885b10b45484553826226522a3c1bf11f112a60d8879688ff0bb442c43bb8952223a1d5c4ab08fd0e063aa86ab0dad0df6025837c86f3159c06942d396460b4a16eca8f01a500b6099802c8513157436f8ddc850f37846ee8b6a84fb1aac113ca330bee263a10dc9fd0d561e72018c5070769001e01880cb000e28e44f98a130b21072e47086e0832f3a042a3412d824e2a62053c9170c21001e0038a3505c2069a042cd7b1b21001e0188619099a00c40038103019612ac6b78a350ce6356461e891f015a19ac58f82dd163a32643828bb907b2074464a82cd0e221c4c38c8a31096a132c628884b1caa0214645888f0cd2072c65f8cd90cda28546bd8d9116361c740538a13146a19cc6b78d5919b219b450a8d7b1b222c6c5dc866f11a615bc5da8bcc814f28d451884cb096a13340188007020612ac06586bd12da0b541788a33036e176c51a888f05c22e145a587c512922cb419f81d70cba196c3b9848515720a7c086878308c102162668031000e040c4be897901961af42558a3505c22c440428a110b122ae42c489e3050e222c0fd88c113d21aea042c96d085e0b52003c0310c3235bc51a86731ab230f448f80ad0cd62c7c16e8b1d19321c145dc83d903a2325416687110e261c640038c8b0cd2101c66c866d142a35ec6c88b1b0e3a28c425a84cb0062032c3378e550c4628cc650821b036e1a5c36683ab0bea2c846dd8721010a284c2ad40858b0e38d4065866f1ade28d43398d59187a247c056866b163e0b7458e8c990e0a2ee41ec81d1192a0b3438887130e32001c6458669080e33643368a151af6364458d871d146212d426586231466086c65086970d9a0eac2fa8b211b761c843cf8de11bd2289422e872d010a0b84628884b006213345e38973170a223c09688d31bd206dc51a821b0b0e322c1708bb91c6a19bc72a8bcd044e37742ae843d1c7a393431485691166144c740884513e62a244e885530cfe182c7248e391c52389407a850711ea23fc497883910760b9c0b58173032e0a7c13e83f9014e2dcc4ee8460814f0b841fc8b7308c2075c2e785d3014d09f64508570825b28d41708b8514662974209827d0259029e03c80a6832f2cdc2e487c10d9504b651981b7063e2d6a042c0cb000e28c43118031099a3954571812d0dd61bb44ab85871c6a19bc6b78a350ce6356461e891f015a19ac58f82dd163a32643828bb907b2074464a82cd0e221c4c38c8c8b0cd2101c66c866d142a35ec6c88b1b0e3a12d42658a330436328434b86cd075617d45908dbb0e421e7c6f08de9144a117439681b710960de41dd8a33146a29744258c8b096a132c10d82dd163a2ee41ec81d1192a19a42038ca10d2e1b341d585f5164237a433786731ade356461e891f015a2c7c64c82cd19b219b450a8d7b1b222c6c6dd879f1bc228942c38e350cd61c1438887130e321c74390845d0e5a0de413e8695036e0b8449c89370b92065c74089f31512274417387610e6e1f1411a86b30d962ad435a803b051202141c08bd0832f28cc0db8a35096a132c10d82e1032e2b3c44780851c4a00ec07a86cb163209ac58a821715890eee55c810d0ced0de64698de91942161c5dc8c511c6a19bc61e8bcd044e37742ae843d1c7a2ab4726883b0c5222cc74089f31512274449787370f8a1f344768939126624d449b85d10d662cdc44586b50d960eec01d817706f1188e6b78a350ce6356461e891f015a19ac58f82dd163a32643828bb907b2) (ReplayFast.packedGroup 6 0x38224fc49f119116562b98983067512a631e8a3913a207ac1038913095228ca103c7eb0c3218f451c8369176e2d64205897f0b29025634d8a33040e02522cac595119102562c68293010e02523bac363102d1d7e046865683df0cdc0f746a992fe0cea31ec63d0892111c354470b8abe1c7a354c9bf0ab118f60d3863d037a1f744bf87eb16b2102c1b2859503a518f631285588c3f1d6454445958c321fac2a6c57907e114de4c281ca84470cdc19e82228a2303fc149441394de062a19dc68f127217ea114c26f1005088e114822283df0aec19941eb83d6284c51c41eb942607ac22482f3088e26fc2ac41eb85e6102c1b288730ab20fc431284050fd62d64528836511fa23e4285897f03a5078e41689c283a71dcc4838b430a6d03863f58b5080670bcc0194073946609c40d887910982156c03985e905260cec19c85390a4a28844de40338066038421b840b013205044df83e709d20d4418586a880e713042ad89a30b1a0a4c02381e300e61a1a070c1ef0816104c51c82b113a225ac0e980e1095228ca0e9c7eb0c322d64564893912661dcc2e485e114a215e436588e111be07ac0e9836907e1074e2c8854d0ffa074c53586b8840f00644a841ef8826284c51c40fd8a7203f2070c4131472284c34d40958d360d7c59f81bf040d01d651c874d13ae0fba019c4c100662a6c4c74033882628e44d0875f037e26544cc869b08160ac44c589d1127224dc49981ef13320ac42098a39131624ec4ca80f913a226840df869b00ea0dd459f8033012a03dc385409581c20252019c999082628e4019807513a2102c26082b10e1603dc47a877483df1fac30c82710b922d643c886cb0ee6168c2ce81eb053a178452885790a2223ac2ca88e111be00042c8849f0a9a24043fe81d301ee1ddc4df8b5c812b102c020804706a20a3c31e8ba70c3e025453e81ef02ca021c40a46518cae2b4c32849a18826265420584c106be0da44c7830907e126662098a330d3626562098a131471263e0a0848c92af0104196470b92fe240207cca3910d22682073c0e701f21c2a4a8c29308c2010419a49498e9a2a2249ac46d16c508b608682f6845308b41148292922f16b424641c1838202ba47fc84b16dd220e2c6888287030e0414848f5812a0ca2209c41311ea0d9447ec507086623e60de83b491eb0d9447a82f30ab2026422489be91eb0bcc47a86190fd606f422588f908160fc247dc59d0d9523e65ac82b1080a1e043b9896a91eb0bcc0d3481f903e2342132c933126a0992474c52901f9234602580490c9d14be519852f02160812441ca330a5e23ea440cb5b1465200624e83d48633113c18c869e8c3f008430f432f900a0cba3b0cdc105a61bbc2ae845b179518f62c5863c8ccb156c2f4463d8bd2187e05d85e48ab701042aac33d1345104e1b286e11466104c17986190fd62d642ad897f081623241f8840514a1104e17981a68067011c01943c388160fca1bac3690cc909f64f1868b141e178c3f4810d08e6082a0bdccbf0cd9033e3d7899915dd032e4978add1255001e2668007146228cc0bd83c30196033c176869d06ea219c43582d5146a131c5e3861f0e7a104c05e83e681f728cc4fe827c819f133455083c30956040c00340cb95420f0c0bd8007146237040658a3511a2033c25383c2819f18f417684ab034e28cc64f837508160fc420286190b0e389411f80cf146620143a087e90bc61a642aa89e30cba2d0c47440cf9916088434b884b187a2ee41ec844f16de247c0568c99195a2104005870505ba19b421580fb081637a42638e3509960dd425580cf1caa133452983f71b561d846ac8a1515f223d4740857f024e20046eb85cf1102220c55a8baa91eb26dc43882d515d123a63e2829491a32a841e184ab099a040c00341fd927207f42fd473d93fa20145f288a70d8e249c497817311d10f0e003869d078621a4518817b06ea28d452e84cb08160eec17083ed15be0fdc39e43c3946228d4265817b07760b8400383c30816297434e837507da2b7c1fb873d900223442e78a6e88bf35ec38a855f1ac215fc6bb8849019a117a1e1ca35081628c426584b514ba2a840bd869d06ea28cc26680070e7a0bb412d83bb07da0c7c56f88f507ee1fa41e148f590de1d643e943c3900223440c88a6f0b620f0c28f84ff140226423ecc7cb0f9225b23e2c11f0d221f123e9c87114c1187e51989fd0c3e23f43ec87d30d8e1aac4568666833b0674519473d90e221bc16a873c8ef729bc364471d8d6637346f0877a82f7001c5198a3902f62bd40b3417b800e28e45098a491465059e51c875913ea066a003ca31000e131c51a40078e3a28c4093800704b606f4125825102ce05ec1ba88d08f8338946e08dcd0e4a1f02414c5871c4a38d422f880d1b8228943378de08e7b26dc4b6471d9472001c4348dc1146639fc71a8a31193e2a8472a871d1462001c1b4873d14691c767128587146a1c74665884b187a02a42278b6f123e02b464c8cad10821dac093887f04420b745c48a1b00161c142158d6f1af61c5445d86cd1bd219cc22f8d771ac63144053473d8816297407a825b024e1cf4253883109a20b840b383f104a20c1c41482c1066123b66c886cc91d31a9449b8b3691a328d4205812705c22ea41f882c114d20cc2053cbb9179a2e0c46980a6919b))) (q (ReplayFast.packedGroup 6 0x27aa0e1c0ed002e070c28389bc85171ab4147835d050b0a9c35841fb84b61cea0bac36902ea2edc51a417582ea0b8451a417586d205d431e840b146905d61b4817508020fc42058a3482eb21bc525887102ea204c4da869306ee178c50683d112fe25c430389d30f3627bc2ce882103f61724417890b050a15da0bac86f06d20bb4145875102ea05ac51a840b149d0a2e176836915ce0bb41b4828b06d20bb420083f1081628d2145c28b0c7a102c51a428b8fe60dd42f18b590d260ddc437887107a225fc4e9879b13de29440b5882103f60a54417890b05162514551437585da0da43498a3508160fc42b5887314660ddc3c285d506ea186c561437585da0da44378871146a102c1f8856b10e628cc1ba84050f36167444b456b880a21bc43883d10d2615ac41081a302d60ffc3cd487385da0da4525897f10de21c41e88a35081625cc48d89110baa21cc56180bf018219da1aac0bd06a9293e1f883ff080a1e6a525ca4b07fe1fcc20285e3099216744758a310d26274c437875108e621c436c875110421d0c0868a3304e206c42be4a4b86d20ba41f8840b146927ae518818b14ba06324a3c75913d523564f187a511aa251c35d4a43839a2c32520c67f13ee155a51ec9d307dd280617985588147028c26f49ff86ca29fa4eec36906a6181451b42758d2625fc13a48578a16274442b835b146d0af615e8292939f28c408686a516aa0bda4e6c5e900fa188a4e1c8691715220612d8a408313062444040898a7602224d9ca350576250c0628981958e0ec4519808d100a130a435c03b0c75218e20682be8b9b28e426c85cc897704ac25d4031806228e239ec5f908020fc2187c6af05620c3a08eca37023a04c423a88690d71184e28381bd0c2904e609c811d0262184a299c533147116ce11f873c835716cc0d543838706318c056891f187a2a1c6324861946a0cfc4304749946a0cfc43145a38b4628d213ec74904f91f4e3ac87d2897312e404947c58eb229820a4c1490f8918ce3198a3083df07bc51a40e7801e039a400c2e31001156e2ad8a348e4f1c9c51c451d8a3a28e23bcc77914711e0e40287828ff3127457447b390d226022abca390aae13ba1f7ca390cfa2bdc1f745658aca28e2094c2f5025114de3fc8536819f1ecc06742c388860b0a178c86b05e110be435842e85f30be46ea44a5894a28e24d0c277100a08124cdca3705560ee41c5499985762b1a4c2caff158d18de32f86368f1312645634029866600a4194477b946206640c24301946a049c4a1833906020c0c3bd453f927214fc49645a585620a942d28a368d4f26144e686a680db01b4557445b8f12116a395c72b146926564e68aa88e571cac1648332856f36d415b498b86520bdc04d806b137d260e230894292b3062c0138ab0928728d41988a5d066524ee4bf81d28d4f1fe435342b797660a1a151c2a3056d244e5e1892e915b172445644978d0e125a47ece2511f90fd61fd83f514dd0be66eb884905f122b645388ad0cad23f671488fc8357096c0d5805c92031d344e9867c91ff050422084ba91fb38d42c38a4e91f3010424948f585e62c5a0c2ca310282130413881848a2328dc284835b07090c3619b8315061a0bb4255896e830b02cc0c580410a21009e0c5802705ed025604a8a81030922c608682f6871b29e44e0838c90fb2b0451948738d26274c483473394720d9439948598a16142433e45b38362096c2d945ab946a106c2d58a5d0661205e365863b0c6a01ec20283848b0319fc4fb84ee85730a8c15c437986f20d2a1a7cddf0ab90d263a68958807300e42c041d7842608540eb8349069e0a4a40ac2930ccb017c3324633831e03fc0c544f780ce0a4a1a1ca33100a22c20f5ca31025613040f540b99c6a38ac71c83431c9e02e21c7ca390a5a1cfc27b426184d60984319407980f227c41c7421f8d6637346f0871f144a11746da8dc91bba087a401c06100ae0eba209ca31024e104a1c3ca3713360e1a332ca3700ce266c33247778c5628c46288c5911fd1bde64988f7195e2102332c06700be0e1a31ec61b07cd0136021804d07cd183e20582c900b5169e4bf896e8aef0a2c445453f83e6240a25cc60f10b1122e6db82878d661c84143422d94721d644a141eb8326010405941db86b629fa049c3d90c5631645b783930aee0d2c645860f01262c2457c4073893a12e2019c2f303d600cc116807303b610d421b887d1479076e01984c1092a263a039c40b045a18f40df81eb0d3628cc260827100e614fc2d140738b4e122c33281eb045a13c4285869b146609c4205863d037e00cc21b8435098207bc2d185250a7226fc03986f704be095c0ed88c500e2268c02386868ccb169c0198369081610dc21a89bf07cd18f611681eb0baa102c34d8a330a7e09c426081b10b45169e01984c1092a263a2d1c79103de1992254ca330216169a116c033086613040a084950919081e5d986d4831306dc519409584ee08b2019c61903d61fac29b863d14722744019820707de13c448981bf146614fc2548b5904e21e4404a82bb0bd20cf424f8188812b18f451c89d103d6081c48983ef037e28cc3f5853709e212a41388791081600cc26080950fd618645ac8005066e06222caca3913e613c224fc82f159106262ca85a303120c4c2bc849e8b2b18643f586cb0b2a) (q (ReplayFast.packedGroup 6 0x3040788247048a08ec5098a0b142228e439f84f70c7e25740ec85890f6e28dc1ad820d107224bc33f89e9134e222c56a890704ea099c07b867b055908362c487b71572198432e85c90d2207e4483890513b608d444582ad0e9220cc2da886483b313dc31f8a131472284450587d50fbe02f405a87e901e20914120862503b210bc34c86cb11be05ac3268235052203ec3a1853104f9076627b863f12ba02fc0608a1314721cfc3ea87df017a14bc12382450482189451b835b07f20fc40ec841b01321f8432a8be50ca626fc04685f31466012c0b9829b00d601b4148820d0cfe138441d8665055624bc3b980030bdd076651b835b017e030439f80bd0a5e0914120862507e2106c32a8be50ca602342f981730a7e081410684e103b20e1233dc67b02b51ede4f18b43154e17ea326c9e31686178c48481ff0a9e2cdc0bb87730f6e184a2f7c695052514fe086806b141e1fda27bc0bf0182284c51c873f1422282c3ea80bd016a14bc3f480f1048e0914120862504762534255897f09ee25e44a685891116276c4f488a31072172429f87b90d220ac43be807b0bc6275428844f78f7e28dc1ad83f907e2106c32a8be5011a20542f7864d00fb1e1444980c500f60e142708205041201f427b4815946e0d6c1238245048208ec15282ab137e01a4035806d0056056410684e1012220523dfc0b5048e189411d8b110d9602640cf85668c7f02fc0608a1314721cfc5088a0b0faa14bc07882470482040c2668987146a225c05f80c1142628e439f8a1114161f5405e852f01e209141208625011a2b342fb85f30f7e28d45188a1314721f7c05a87e9048e0904312804b0c7e262c17b84930d0e0f84208840900d626fc00080990522052c365881709fa28da3dfc6530b12222c4ed89e9120e1a4459b8a05118e04343df48978f1e196c32e85891116276c4f4890712121a4415882951686281451b810d07f22f4c17b832316e51efe35d87bf04191e3e05e82470482189432a865908361c36025898a8d0f283c458452f85c228d2283ca3d14710b6e26682da8963202c6da40438e7e010c29740f18a0e03c451c8439087626fa1d6c21309610e2e537815a855f0cdc19e805c81e302fc07882410a0e03041c582ae8743212c049439f86960b743c18ca0871728d44348a6b146d0abe51a82e114261ab415783f901f228da157c6ad142608b451a840b07e20d441cf83a100d9087e20583f106a227ec1cf806c81e302fc28380f1087210ec4df40f18a0e28e473f80c10d0e1e3c71a8d5901e21d3464580b517720f643ac8777194228cc4d88de90aea395415787db1b82141c1208a3514d636ac3818ca10e1a02d45dc83d90c5602b464b80bd179a23dc336842b1ade28d433987190abe28546bd8d91081628c41ba869715f23584405838b043d0e5651a840b07173754424887301360e541cb806d137d0abe120824501e20abc3ac879114610abe2838a39087210ec4df40f1848e08ec1d686db14620abc25380f0855f0eb451886db048e129c157819311550abe0608507017e1ab41d686ed0dd60abc51c8a1311d6050a157ca3706a6126415783f90715115659c8af8875b02d405e80c10a0e02fc356878f1c6a1a1c12382450482189411d8455075a088444b8bb9147227d46f48a131ab2129c46180f50056054c01d88f914d628d247ccdab11f21fa44c485e310d623842b989790cf123e65a483d90c5602b43bb8c99192a0b3465082dd0cda28540058705085628cc73f8e551b82322c2ba869715f2358454b8d7d0e2a157c405821e918728dc5358a34912f141c05f80c10d5a28e450985d5146e29ac51a450588162e721d6c23b048209141238507017e03043568455075a007c5188a3508160aec43943ad8182141c05f86ad147228c4370823b04820914123868708aa225c03589bf004a0d4404c809b075a006451a840b08c2250a1d6ca331472284c14980870a0a175433f820900ce0eb2282ca370c8e1264282867f0759225e51c86e1146615f444b84cd004e163244bca3912fe150a439ca3505c2260a30ac40b14562b1c33f84990baa28da22aca3908aa1b843c88a3088ab28e45188021003a284c07885b108aa0eac319818b146601fc3c18614904325642be4025813a009414745078a0e0b8451a4813907624a2283c5071469105e07f8416892b1254260848c8103020403789ea8c9b0c5c202864c8f0b21ac587470180761c040a9464d862600ec32686348cef28c40c988f88a0f141c5358a368aef1254550848c8a0f141c05f80c10cee15da309c65b11862f6a283c6130a0d1b163f48a130f8a21bc54146138fd228cc1228625148e284c4a386ed0dd623ac5414507848a08ec2bb80b5048e189428380f5137a184c519880506ca291c41e87590cfe1b143c28a330dc203d40028a310b62056a3c2c3650a0e03d40f0807b0b921d5c1f88401094e295a3b1c1770d951d5e2058a348d8b28cc3d786c48cef0d9433b473b899a168a303c40b07e115de07a8247048a28c42bb860714691ac601b89ae8c0f03041a88285137d15de51c8a130ec61a6c519456b8616054a198c2c10b5502de02580a1016e28d420582e106610f462f1885c821303b408443778be628cc40289fd0eae20d21bacc5114622ee44698afc86bf13344d1435d86be28da153ca310eca) (ReplayFast.packedGroup 6 0x17ec4df893712222464000809b07de040c0b986c687df172459b81a90cb2106c046836507610c8e4de850b09ca2d0c14a85c9166e05dc0bc8a350b7a0c8a1d2c1e503d2142c27080f700d211bc10589bf100a0bc435286ab00020a5459b85a905210e362d48b368647106c155c2e107e101e60178245047614241ad82ab137a01a44df809907f201e2155ca3505c228d419183f9055611845b94235821a08d21c2c57519161c0c1ec862b015a325c38287770dee0d2c336842b019a1a5c57c8a1b010a1b342998b6d09ad0c8e05f80c10e7e091424385ad1462091c120829300060c8c4df802501360e140868a35008200e4190837d12590e16120824714620aca01cc4cd092600e416b437d817a189415a877286431f443ea8320864701ac1594321833e25ca15ac7e108362f4c51a42b3946a064c4f54265899a009a11ac839126e24bc2668026843f01a451b80c106b2087c2058a34843f28d45298a36841b281408689ea833f12ac4bf877082c723cc33c40cd946a35bc0668718810b28d46b780cd0109010e33088e50ca900be518802f033e1d2c000874d1472010c22289be808700bc3ed8163017a2f340a6862b015a002c02180f10fae067c3a58d590002212c72a8741194228cc3a68247048a090411d80b5137e2ee4034806b11a601145b78c990e0a23dc2898a351ade19cc38c81d912e612ac4bf8159005630f4110818f05f20b743368a151af6065c6b080c918a1065e51a86731b221b346b78de91d0238944058d770d6a065a0ecc04b099a0bda021c0f102c600bc3eb87db033e1d2c3a0874d14721f3c12282410c4a030405e80430fce196c32e865f0cc2099c41d877303b2083451a894f0d7a29ac51b420d92de08d44848ad7120907664898972833f212c0b18e55005e1d046508a330e9a28e43eb87cf0fb609141208625052e010c106802f02c61f3c3ed80f10c4a26344c3819f0d2625fc5808173017a1f9c32d865d0ee60764483419f82c60904122802f0e821d3451c8297008628cc12384cd0c6628d433b82f918a20e0c4258e5519421f5c3ed8c3d123e31645b78c9911ee067a106c96d12e605cc4bf897d187a02d405e891f17722f343f380ad11a6196c32e865f0cc204dc133804504ca23cc34f89db13d2326449788f710720a543dc8c510d76067c4658dd483b3277c4ed888a833f0e0c0058c3d123e31645b78c990e0a35bc51a8e8101e238941228de9016a02f45dc8221179a0e7c469866d1ab203242158a150ce635846bd8719101635dc54b86b50d9a065e3908be10dd2065c414882482d735842584163805e1d3451c8449088e26fa068c8391159032635b857515f102ce3758742805f030405f802f0b5a28e44e989f3033500be05e80bf018214bc3f480f1048e0914120862504760764283873f0192058c05984ab12fe01f42ec802f01a22c9c16a402f81e20764283823b0c4a090412282470a5e02fc060873f0192058c51b835b01660fe41f884ab12fe1e0c1d2802e80fb02d41238625047621ac3c281530132067a017ca3707f20d6c05a87e9048e091412086250476205418b802f00f902ce07881d90a0e08ec3128241048a091c29780bd017e030439f80c902c628dc1ad83f907e2106c0b580b30fa2083416a40b38a5e076405e80f10a0e08ec3128241048a091c05a80bf01821cfc064816302d628dc1ad83f907e2106c3f4878312de25cc51a84cd0b2e28640598651009605cc343847f0522216c2ec84d30c7605dc1be420d8be61952059ca35146628dc1fc835b146202d429787e9048e09141208625047602340598a3300d601b42708521041902ce4df80990136087c07f82b316e60c8c059421f85ee081419184e1043e0c52159ca3702c20b5c27e838c843f00ec40b420d9446104a0b5ca3706b60fe41f8841b016a2ee41ec862b015a002c05e8bcd0eee32643828375192a0b346ac85131b5a02fc060873f146239546f480f11c4a091c12282410c4a08ec00089bf00d603443c1839f12e628d46b7866d099a087c4f586730e32285401382f70abe35ec0258d910cae1acc0468dcd140e01b4392809109d61ba417c8e8117b103460358069146e0d6c1fc83f1083628c43e886db0caa194c0ad808d0bee012c0c88a0700da28cc17b80d709c214ac511866501a216c41558b7282c702f40788267016a14bc3f48625085e1a6436588e111be058c0b5854f0ffa2a54326882d05a905ae4f1842f0bf62424345882d126a0b540b5896e82c712ac3df40c984ce196c32e865f0cc203243b989e30f6e25f44bc88f30c4e27a435d87a50f721724242846f140a21840b1855110c9032651b86610cbe197432d87e90ee6099c06484ab11e60acc4ed89e907f20fbc0ed82b5070a172441c8a05125e28d408684cd0b2e286420940c984ce197432d8773146208344ef890701922a9a106c65d0cb61dcc51b8a310642197432d8773146e20e4064850b13a6276c51c888b06b6261c10684f2864317243418691134a241c4828a390a16276c158835b111613cc4c386790cfe040c55c87d10dda24bc11a82910be61fd451a88a7064223444e7438593b61a443dc85530efa0ac403d851084cf27e4404898d0ba1083633f892e81931dcc51b83ef15aa241c13a835b056203dc1fc815b07e22dcc0c780c9071a103427e41d9817e))))) (q (q (q (ReplayFast.packedGroup 6 0x9043128a37005600e403c80850ee6053c3c0822b11be033411d8625048a091c078802f146202d405f80c10e7e006451b8241017a16b40158079053e021449b80e10b3a053c115806900de26fc0308001016d03360f384e10b16201444287ab11ce048a05bc2f10701021602b802100360a7c2fd80f7010a17ec344829f0a1613845a189090b16038441682f114b102160f38aef0b1a02440338a33052a27f41068a3480f3008400e80ef0b62056a02bc4ab12fe16da01cc021003a1fac07785b109a100ae14f81210cba00ac4028a330b1603bc10984e103cd00ae59b804b02ee060c07086cb099a16dc3e487cb095625ca00cc02f191602d45dc83d90c5602b464b80bd11a62f343bb86f701e202fc060873f0b0e16b472a8e350e061c145188e250c4a01e451b8dab0cde0064002802b146632842ba89b10cda10ac01c865d0132015c3e187d516b21b2c5448c51109630f40d0809316da35646c28a1b1ac618c438b8a97065637a42af853280af189405a80bd000a026432e811f005e2ee44698bcd003e19bc07885871c6a389459b817702fa31441ba80e10d96319461e87cb151237a41c24039805e322c05a8bb907b202f44698bcd0eee00ac5198ca113620064002801f00f228dc6d580f1017e030439f85ad1caa38d45188247048208ec01c810d00c208641088217029e019c14a81f30bf612ac354810d0aea19bc51a805713d63a040ca84eb10d22744481846105c20ac418b8a030d3a0f6c15f40578e060f6431580ad192e1c143bb86f70cda10ac066855f0b0e389435481f9187a314463280c916da286c26b8bb3010a122a01cc0b5005628cc6508019000a007c03c8a37018202fc2d68e550e7e28c43128039052a17242f08a3500ae1fac528886b080a118417083150142102c4394057805e322c05a8bb907b218ac0568c97017a1ddc37b802b146632844d8866d0aea088434b8af9143601e451b8019000a02fc060873f0b5a395400f8039052a178423a85c90e061c14215866f01e209143128a351ade03346bd80571ab235840cb40998cba047c3e787c70ec62cda033c5e10c25018612282410af9015e51b8a1313e621a44e889c3023a1abc3eb87c7056221ac1864039805e322c38180b517720f6431580ad192e1c1405e88d3179a1ddc37b89b10cda10ac2ba8a370cde36ac07885871c6a28c471289390d5230f442580cd18a2024c2af8b6d1436135c0428db517660a1c74089f3146e27444348a13157228d41708461099a28c43128929059621cc1ed82d716e6270c15887cf0ae2227c20d88d080570064002801f00f228dc05a80bd018202fc39f8a310c4a27f40c4802b0c4a28c405a80bd017e030439f8079146e006400f8189100a00141238241023e2cdc030804b016e16a40bb810d0d5611b4070869d05ed00ae3b982950d4a24a451a840b116a019a00cc079146e02f405f80c10e7e02d451882470482189400c8293005606244fe819d00061dcc14a86a51572072c51a402b80f200641498003017e030439f80bd0b5a28c40788247048a0904312802b013200e42988a328073082c086806b137e009404d8039064224b402b8772831317dc402804313fa22142f086130bd61ec420d88e70f56012c51a88f3024621cc23082e1059606220e5c4cd0ced067611a8a0483130cb4266892e824707b42a78781051a072a04cca33146e086404c812303ea0aca091ca33146e0d943c940998006053c0cf8b43120e03dc04c402b946601e400c8293000628dc05f80c10e7e16b451880f1048e08ec33f89f3031208641b28793024606743c981231686127c255802a833b067c04c41898cfe0a4c00180bd017e28c4123824504821894105810d00d626fc012809b00722ae43b9832100ad02660c486a90132074a0c4c19309a1053e49b89390ee602662e485ed0271015e3f08a3508c216aa01cca35008200e200cca310482006402b89fd0311019e51a80bd017e28c412382410c4a20142fb850f17ca23440ec84cd00d600944c5405780ae00645188241031202fc060873f146a281414e8a371462091c1208625100a17dc0308939157224a426688b511a20bdc02f82cb146a102c19440639426187a030c625017a17dc4028043017e02d41238241052a172459b817902ee239c36581ed157213340ec878f00bf01ac0124057805e18bc6d58a37191602d45dc83d90c5602b464b80bd179a1ddc37b8c9301e202fc060873f0b0e16b472a8e350e061c147128d590a26015c10a822f00ce017c0318a33193e26b44028ca9033a0dd465f87db0eb21a5c3368e8115f228546f48d611afa2a5c38a86cd0d66202c4134057821a0a7451b80bd005e03c412282410c4a08ec1d2802f19161c0c05a8bb907b218ac0568c970e0a02f44698bcd0eee1bdc11d8625048a03c406080bf0b5a1cfc51b8d590a260434317829d003239545188e25048e090403d805700c221f440282f10d4a1aac6288375069619b450a8323095625fc61e884b012635846be8a970e2a1b3404c897f187a28dc3378dab0b0e234c71a8bcd1772139c2708e81041e327c5b6880b056d02664de8069137e00940008099052228d44f5814f06260cfc242812107190c8e35282f1017a17dc402823b0c4a0914078802f053a0c8c05f80c10e7e1a9405e88050b5a03c431280f700d2) (q (ReplayFast.packedGroup 6 0x18a42b484030506182c7248e391c5215746ee816b1b9100660318121146e189405a80bd01320b640308a33016a02f40318121003228dc3128099144e09142384063817a28dc0318475146201845198019048a189406080b500fe28dc3ee8a37117e21a41b7407f852a01fc3e787d5144e2a24238407f946e17845198a3508160b843ee807f146e21b435c882d0162284c54482e70f8e060a058ca3308e228e203fc3f10d5e21a4066406180fe28dc09e806300320914312823b018202fc05a80bd05e217dc03080b1146a03442e48a630fba035c0a58a3701a217242058a27100a0a6c07d86ab043620ac240821907e2101434c847d02ee18e403d81390d01052e148889d167504e607b81e881af17dc2e48a6311ce2014021816d0b52060c0b982950f961f943f681390f6229144c3897912ed034651b87dd117d02c64028a37166e1f7445f4061827a02f4122801900fe28dc436886909de160405880f10896219c40280b505e2018c12382410c4a08ec16a8a3500c201fc51b8019048a21a43bc406181a2012c4ce8867100a0bc40ec80610b66229c32187d903121b1a068c867166e0344502882f168624dc24f86ab095624bc582829102a6253c16840b1821a080c1134085816228c203fca35010a04f40cb824500322904113810d00fe091c0ed89a9137e03a42144085848a006450987ba80ff02140cb82450032290409e82470482189405e8227021a01fc41c80cb03b20cbc51a841b0f76284c0ed8a5280ff04f40cb80bd1462091400c8a41044e043440285f70d8203ec05a808500c6091c12086250476172459b8a3514c6012c03f81d9081627ac0a788a705ee0b8441d84cb01ae05cc0a585a90fb20a540d7863a81af290414889cb0a8201ec3dd8a1303b621642e683f109f2079406b83f4810b065c1228019148204f40318625126e02f440285f7044e244405a8a350b922cdc0218be50816239c17081ed033a201452087bb056a284c0428946833b0a540bb8635080a0fc41ad81db142628e20cbca350816065c1228019148204f450981db14a5065e1228019147214c42ab414f83b224ba09ec0f10c4a018c3e787c7027a28dc05a80bd0eaa053c23681830312197c12280190eb221b42c0844b15e617dc02187db0ef2099c49b8a05168623cc3bf86ba829f1894122801900c61f3c51b80bd016a1f1c0cb8625048a00640318a37017a02d4416814f013211d43ee8570832f279c0c187dd117d0626365814b0fcd060e2e48b3702961b2a0a7ca370fba22fa09ec019048a1d6451c850909e9048e352811d927224a2031c0631466048c08e82450032018c51985f7100a04f441a87590ef10476352811d00c628cc2fb880513fa1a9435f87af052e20d43ed8343097e006407882450c4a08ec1338183146e053c05e8042830728e4231850901d2079a0a7ca330d4a1afc3d487ad11e607f209ec2450032018c51989f70ef1048e3428a32823b28cc49c837713fa204c14840ef9462041c058c4c705ed021650987d70dd61bb42bd406380c6006412382450182021451a80c100c603c400c8247048a090439b89bf016203bc50980f9146d02162e9808481df0d644d440b18e6e284c1708857090202c416182b9146e0ac443481ff132e12ac4bf8a310ee2220a042c48f1471018e5188a35053e0064122823b01de284c4f982e100c61f5c37586ed1512136451b834912960fe428580b7055e04f44df4063946a03bc5098a31024628d417080ef13e6284c12284ab010a328403187590f0628dc42c811c810b0214518897f109630f42558d6f146a19cc6288383001602d45dc83d90eee32643828d59017a2f341ba8c95059a144c38c80ef14260e7c3368a151af6364436688d31caa0a7c12382410192358440586b5029e03c40428a3112fe212c61e80bd11a62f3405a8bb9146a0b8405f80c101de27cc5098c51127238d472a8575109a0a7c00c8e25048e0914120894f1bd22f8455c892f0e4a043416586e905661cb417c8de1144a267c4068e3d1cfe3934314856908060a0c3058e491c7238a42ae8ddd16fa2ecc5b68c8b016e06d44a484810eda28da0a7c96d099a19dc17c8721109602f45e680b5177228d417080c11c6a15d4078884d053e006471282451bd22f843748de10e5a28944cf880d1c7a39fc72686290ad2100c141860b1c9238e4714855d1bba2df45d98b6d191602dc4e98949137e12042a98a3705620fe428482a0824700641228123020a1e32091c2e1018227cc0788939003226fc0918a3713a203e42fd81ff090207cc15882c5125104f61528b7282470b841fc8359054a1db4529831d16e504761fc8925035503be51c8019048a11c2066c13d016f04143c64085946a0064123808505c612742464085898228c203fc04b021a267203cc9bd12b2079a030c80517c9006600c8061146e29ac51a40619472284c43489d10b29015e51a8461098e255c15e402f80d60bda015c021003a03bc2d884d0803300bc1238245047600640308509160e00bc12280610a1208ec1238019048201fc3f580610476091c078802f1462006402b80bf01821cfc05e85ad016a09141208625005602141be877310121ff403c878080ff087c0f3809100fe27ac51a407991be048a030c23b048e03c40178a310032015c05f80c10e7e02f42d680b5048a) (ReplayFast.packedGroup 6 0xe40248a3505da28cc51882470482102c2e4805d0096262c24180630d2a00642058a33048e0914120823b063e0244034806b02b601fc2d84091881626fc369809b010e21ca02ec0bd0032091431281890cae01ac02e4049801227d40a5890d0cfe00e451a80bd146624dc49c8a130032091412086250b92012403580910912120c09e804b0cae0234369413d8482091c51880ff0a2a065c04385b108c20aec09e419780321b4a048ca13003218944b687d1012101261028189011a012c32a899d009104f620583348123195402ec08d0da501263e8896c8013052c49b8939146200e4123824504821894004805d08ca11ac17b8a350092172409e405d8072052c0488927021a01740048937127228c45098019048e09141208625017a17240c4804b05ee06342418193031e25b408189e10fa21f5c37688ef0caa271c0cd808d13fe23ac2738197081628d20cbc0a5032d018e4bf854280bb28d405e80b5017e030401c814b1ab202440788937127228c400c8dc11c4a091c12282410c4a37a45358a3700ba11042d680331c6a249c086819c80bb00e40a58009146a29ac51b840b18a20e0c05a8bb907b21ddc64c8939126e061c05e8bcd14622bf464a82cd00161c142e480bf0182356417680911426091c12282410c4a08ec72a805d1cfe1a6c4808062827b119423582f700960622031c019146a29ac6d58de9081619cc6b780f10b0e370471282450482322c33485a30f220e541ee84651c690176176873f124e04340c4804b02e60c7c02e87cf0eb2215432a405d821a274450989c7047e23ac43886ab00c625fc5d640098072052c0488937126624e42338927021a37a405e80b508ce38d427580191b8203c47128247048a090431281a1017a002450984eb1462006412382450482189411d897f0a86120c0c582f7004e012c09e805c834335640ceca131202322c6288383192e2ee41ec87770dee061c5e68a3115fa0d2c3368a1500161c1421585c9187a212c25c819d1caa120c538818b009606a449f87cf00fe175405885b0833b358454b8d7d0e2a1b3473f8a130b0e202c2034091926e24e450984cd12220244035819d09d628d45188019048e09141208625018202fc05e840b06a226fc415898b0136172402580411302060c0d4839914661e443e78614833b02440358a35099a24dc49c8019048e090431280bf017a102c4df882b131628ac2e4804b0ebd065e51b84990526200c1c34183946a091c1208625017e02f4205882b0e1a24fa048c9330482091c16d84cd0316099451881d9131a284c00c82450c4a08ec04884eb027a01720a5c039048e09040a580bd030628c412282410cfe27d451a840b05c2065c26685a2832f28d44fa8a3313da279433f80bd029628c45098039048e091412086251256110423580850952012c0c485dd0df619843e88b90830724a4498846508ce11ac4c3898d03b20994048405f9462009c02f855a829728d401c8183029604345188019048e0914120862513d6102c0c7819700fe16c415d8872832f102c51880af01962014234881f0109052e0868247048213344c3898d05b6246c0ec8265012318941228189146a0904123818b1462284c00c823b081604f44ca8197146a102c0c5880505c228cc03f857d012225642f282bb0295065e327808d145608140528991137e059c2f8806909ce16c43b289bd0d8a28da0c4c6530cae02344d0413d89da0da409e4183821a28c450980390032091c12282410c4a08ec33f84eb08ce24bc2668987131a0b6c0ec8265031604f41b4805d946a102c509867f120205ac27185d5033628dc4ca893f14661e4402e8499133105ae51a840b0f9e1d6432782e1146601fc2be8791011a163415d83b102972704199413d89e2158c4ca87cf0ca500e601c8a3081f70bb4171896c81ab1bf429e40cd899a13042a140b786ae28e2057c35306ca0da451b816b147100e60608245027a00e41b2835106d228e40b580b6807328d4122801905c203ec205824704760fc41fb83fd030602f411d8241048a091c0788e250032370451a80b5177203ec110813d029636ac6f482e108160fc406a875914261f744008e5507b218ac056877719323254166884b187a002c382896510e221bc3e986c500720d2c336842b1ab2062416484c7015e14f4066805b12a106264fa858711a62f3471a8c510126048c4b08060830728cc05b89bf019a1dd4160830906162b1c0aa85b10796016c29c8a6e82d7284c52440b7816e28ca063c0c712a103561fe83f7100239541ec862b015a2f34469877719323254166884b187a002c3828a391d021de427a81ad09de38d406a8d6f01a614a42c38a6f0cda27ac0ad842b18a201bc6ac8a1503be024c22f414b88160d4c529413d946a102c51b835314a504e633f85310cf903fe07f818f13d503ee05a8a35081603c412282410c4a035c51b835314a5035e17087eb12fe102c40087dd16b2074c2bc83f106ca0da451c81670aca150c33f873a81a31a2448340cd817e03044df88db06a20a8a058ca3706a60fe44cd407f8afa085451940638afa284c37587f900c601fc2be8215146502663c088c8811f03242bf407f852600dc0c9815480c7023c0488158803300645358a3480c335bc50d8d7b0e2a22ec2af86b31b9a1c94374872d1bc228944cf8e3d1c9a))) (q (ReplayFast.packedGroup 6 0x39542c380191b82389412382411ab228546f4805f100a1d5c048405f9466328431980c902dd000628580f11472138402e8e81048a090400080a5010e25fc06840018a1603c46ac8c510706002c05a8bb907b21ddc64c8705017a2f341ba8c95059a144c12080191d02017471a806d137e027400080151caa161c5188dc11c4a091c312823b00fa30f44258ba306f219b450a80871bd202c432e8a3500be102c5cb83f10afe101409e40b1816a189434c840507e2102c51a402f89e614c464f8a331b5602d405e8bb9179a0f641ba877701a631441c1800b016a2ee41ec877719321c1405e8bcd06ea3254166866d085602fc0788e551c6a161c51880191b82389412382411ab22854017811f0d52214c61e884b00be2e0c5cb8af91bd215fa017cc51070602d45dc83d90eee326405e8bcd06ea3254166866d1ab2285400587050856395400480191b8203c4712802f0242094c2c28d6f1b0a35ec38c8d910abe1acc38f8dcd1bc2108c4068de9144900be31280bd100a091c12085c90352060c025802e814b1bac059827c810f35646288383016a2ee41ec8777193202f45e68375192a0b34518884b187a2e8c1bc866d142a002c382851311a63954078801900b235846be8a970e2a1acc2af8de910161f0203ec7eb12d61aa424f8b5901c2172414a859d0bc2294414888870bce18843e7865480db28e4270850b01e2091c12282410c4a01a403582f7009602f40c4806d0cb6197449d406d9462212c6288c3d123e31645b78241048e02d45dc82f70096017471a8009059609143128bcd031205340e88c9517460de40788d5918a20e0c518884b187a247c62c8b6f193205340e88c95059a19b450a800b0e0a144c33188d30032091c12080270316063c5a48195032202d45dc88631caa3a0451c85871b8238941228625047637a42bf8059027a1edc20284ab0b9e0eec0fd83cd0232104c17e83e30551019602d887280bb28e41228779088a110c4df405998a228c461e83a080731334232892e804b04342358928801301b40048a390072091c12080c1017e1cfc03e84cd146a102c052806500b20434035811d004a17244c5804b00b901660328009048a28e400c8365014a01f451a840b048200e403680bf01821cfc518824703b2099402e85c9053e048c519857d040a179402c839710e50196052807d099a09041228039001228e403680bf01821cfc1238005126e24a40868065100a2684519857d010e2562032c24100fa13341238625048a03c400c8039001228e403680bd017e030439f8937125204340c58a3103b228d41b280a509e6142c1708d5911d2102c2d68e551d02193c0468991033228dc24f8064814b01f42668241001228e451a898d0c4a0914078803900da02f405f80c10e7e091c11d84e10a6228cc09180a5000a24dc494810d029e177449f8661029620bc05880f7160a17ec4ec88f2816301e446a80b0829729ac51b40b191e61eda052c805099a02f412382410c4a17240d4818300d6076203ec625048200e40048a3900da02f405f80c10e7e02d451885ad06ca091c11d892f124e24e449b810d0b9201f4270851f0a5214c451988050342298c49f85f10eae28d40bb85a900960b844f586c705ee00044df8069029628dc0cc83f5177e0e243ec8a5480fb02d40368039017e002451c80c10e7e24bc49c89370b92249c08686250482091400c80bd146216b41b28247047613cc0c4804b031a0bdc03e808d0c9217fc102875703420ebc51a817709961b4c034814b032e28da03ec625048a02d449c89370b9202f40c4824114c619542be82050fa21f0c3ea8059009225b41d582ed00fa16c405886cb0bc202920ccc19907f60fc20cbc5010331052e2e486cb01c21f243e587d9000e0eac2b58bbe814b05dc3b9406d816a2ee41ec862b015a002c05e8bcd11a61ddc64c87050182002451c8039017e16b439f8e35003219fc7408dc101e228c46288375192a0b3403687d10faa20141cf8a33194219b421580a51ab228540cb814b033a091412084cd146a0b842d1419d80920672036c06d081628d2036c039001228e412283650cfe13cc28580b5017a03c43128091035625fc3f5896b120e1a3c344851d146e127c5ac80e1105a172414a859d00d906ae00482450cfe1c9c01c800914720d9406080bf0b5a091433f84f30e7e356472a8e8100ca28d20d0c88501971dcc065419d987a212c064419794d628d20a5cdab1bd239542c38e251ab2358454b8d7d0e2a157c4058406814b102c51a4093881628d2036c2910bce1952032cdab146e02d45dc83d90c5602b405e8bcd11a61ddc64c8375192a0b346288c3d1462212c21383790cda285401c809100161c142898de91c6a03c42c380191b823894123862504760b841f8840507ee0ff4049865d0cc601b404688d1027a15fc42483c9172e16c401b806480db0064123824104760ebc36980d900d201b40ad80cb14de133415f40939b5628dc518884b187a314405e8bcd016a2ee400c8dc101e2389431286550d32023404980a514562ea42bf88490b6104f64698bb90126077c4c485670f6d024651880bd0032091c1208625127224dc0d485c90096195404683a9075e026c06c89bf00d60bdc0c68a3505c2132c1f883f707fa29ba024c97f09b9002600489f50296243433f89371272) (q (ReplayFast.packedGroup 6 0x7bc05b803b0ace25040aa806906a22e3205bc545139a017c44d886f0f8901f64e880c11426000420d824504820b8405b840500f902de31280f1016a0b840608a130482000420d82bf0032091c122823b016e2d6432e81810d3218d403d85db0076166405d811b05361f141a88a33146218cc02d88728177274420d86f311d603dc4b281e103d2054c51980e503ae0cca05bc0b50c4a1e0407889d116860b84000841b0032091c122823b04820264467829501ee0a7c0ad8029066607bc5c680af0bd102ce5358a36816328cc1dc84990c461634052c06f03ce0dfc0f440a193a20304000841b048a090420282e100fb0fc41b4835112ca01ac519878b0afa084c23083328013091400480a1142601f2050c009048a284c3bc407d9472005c22289be8013002403e4017802e004451c844306d901f64df8241048e28c408380ef0082131c00c80010836091430682e1057a29ac3258a37015e1a6c296872a8013000420d82ef00320d8c164807d08ce016c1d980010836091c120800880fb000420d82ef00320d8c1f88247048a09043ba8a3100fa035423b85230a6a1f744f583f5146d01f626382c90836016c03e860d12a1024e51b83610ed1024622281c0811f1c546b78d7a810f0f641c9408587760e2a03ec0a101760eca036cc5916dd012651c835b09e5007e51a801f00420122032c135017a21445398a3280bf06fc3ac8250805f1a4410087b90f6a23cc4834027995a330a004ca35059228c44a184c7018a00a43068292800328d40138a33081602bc0008a3100120b2c170894305fe0fc2000c027146600044fa8a3100120b2c1238245047628d4205805f0032009c5198001146200241658247048208ec370802e80bf0b844a1833d14261b840b3869b0c12142c5838646805f0d9451a840b14d60b8451b894307e2001c1828307066e0ce41fe88e902e20552013c05f146a009c0008a31001208e4017803314d628da02fc0bd016a28d400c840b004e03c40008a3100120b2c12282410c4a284c36d897f0dc20b840668943005203f402f840b146200cc51b8353158e0fc406283bd07f61dea02fc973123a243c2b6879100ba28dc4e8807c80bb0d4c3c4402f94262c02013c0bd0012009c5188a35003214c4120824701fe0b2c205836500b621ca013c001142628c400c802f0482091c0858a35010a012c263802713d614ec004892301fe000412286250a0a28dc2ea859106d205aa017c241048e28c451a80ff000200241658019005e01743a689d314262bc4480813906d2248451a8a3105e6102c4a1805b13662e340c2405d8002284c6288383001628c44258c3d123e31645b78c990e0a2f340a681d1192a0b341a5866d085615d464580190482091c51a80ff005e07ac5a48e351cfe35bc078858700120b2c6e08e251bd202d42058bb911a6016450d8d7b0e2a22ec366871f0dd21cb402e80af0d36261202ecca116da135c35a8dcd0dde28944cf8e3d11fa15745d982d2805f38d473f8241048e28c451a80ff1ade31441c1884b187a247c62c8b6f19322f340a681d1192a0b340058705000203c42c380191b82389472a8a13005e00045098a3100120b2c00c874d13a62bc409c8369146a102c032402f99160d2c2ba866d0856017451a89d1005d01760b38ca10d2e2be450d8d7b0e2a22ec3668de9016a101c5dc880f09ad01262058872805f29ac51b4001947228c400482cb048e000401780c1017e16b451a84c105e6102c24683f1060a0cca017c3651471000651c8365000229ac51a4001946e006451c802f0a6203c43c98d5918a20e0c00580bd179a05343bb8c990e0a36ac00084cd00ba38d45188009048e0914312823b016a2ee41ba8c95059a144c0248c3d10962e8c1bc866d142a37a4518884b187a234c5e684cd1caa3a042c38c511b82389402f87d10faa201440487fd12e632844be897901922e8202fca390a620b2c02f8179146a023450f405f9462212c61e8a390a6213cc3c988d3179a3954740858718a20b2c6e08e2500be234c5e68131110a1614650808e80bf1dcc01b857f00b203243f485e3194205242e7850303be0a540ad8005079a132c51a403790920f245cb85b1006e056c0aa80f701b901263f5897f16b2040c0e982ed01261532017cd5918a20e0c0058a37017a2f340a6877719321c146d580f11caa017471a8e810b0e28c400482cb0032370471282450c4a08ec5198c9f100a32b444288410a2602d41ba80d30cda285401787eb0d5225fc5ac81d30ee6161414a8de90a16278c2fd80050afe322c07b8a350d2e26f42058455003621ca017ca37146200040038a3900120b2c12285cf077628d4265840b05c20c02000c05d1d0200040d680b7017a36ac51b8c9f146639546288383001628c400482cb003237040788e25048a09043128bcd11a605343bb8a351ade32643828cad1082356433985130e32157c05a8bb906ea034c3368a151af636443598dcd0e4a102c06b82e1065200a461e81ef0096212c35b8455127e358432e880b108900060008a3714d628d2000c00114d628d2000c05d1d0228e41228dab005e01747408a3900121384000890f00be01243ea80930121017e6288383001638d405a8bb907b21ddc64c870501e224e40048263030e28c405e8bcd15fa3254166884b187a2e8c1bc866d0856) (ReplayFast.packedGroup 6 0x135c5d987608137131415f406980d205dc32b407f8eba2d1a03ec933055901e605683830c5602a4627406f85d21232035c001078501a6448863880c7197c3f783d080531f940b1802880bb1ebc10c8a3280b735bc51a86730e31014614082be809f28d40278c3d0df231945b787eb11a6016c0278c3d0fd60144518405b979a05343158a31008a2ee405a8129024e2994177872880a728d4205834c80a3049c43f404f863205345e683d917720ffc2e28a348073103c1b183e6806f1fcc3f58c8b1996009637b876a803728d420585a2801328cc0d882190415001609f8a9e800329ac51880050002106c1228241146e1f74012880105c200241b480af06ca1594028867f0b4500261708245000a28dc3ee8a310002106c123823b04820fc4004801b12fe014a004cc51070602d45dc83d90eee326405e8bcd06ea3254166800b0e0a002412380f10002106c5188005048a006451b87dd100208ec6ac851305c20fc42028e55004a36ac4698de90b0e38d47128dc10c4a00dc4bf897d12f230f4001884b17460de433680390c8a196c32e85730ee6013c4bf84ab1772161c71a8e25105e11bc58280610e02262402c404f852a013c50987e91312145c1a4868302d21f8a027c05900c100e66288383016a2ee41ec8777193202f45e68375192a0b34518800501e200dc4bf884b187a2e8c1bc866d0476091c00c8009146e000c00587050002106c4008d590a260b841f884051caa36ac4698de90b0e38d47128dc10c4a1a6402c8060806f31441c180b517720f643bb8c99017a2f341ba8c95059a002c3828009048e03c4000841b146200141228019146e1f74400823b1ab2144c17083f1080a39546d588d31bd2161c71a8e251b8218945a18053187a000c4258ba306f219b403080590d322d142e44025800a28dc51880b5048a000420d8a3906ca0b841f8824100b603c4123862501ae00e2002c0051461006e04088b2800b013c0578005009e090400d8a3900b6000420d8247048a00941708038800737546eb88491692258c001803680730fdc1fe85cf14de2ea45348330800b001402780010836009605782aa800b013c120801b1472016c0788247048a08ec000862512fe29ac05a80af05c210141fe8a3700a61aa44f18a510fd6142c5ac84f30ee60a5433f85fb000a03dc0f382230b560b2c01c802500f1014e078862514d602d42028a3714a21fac031404f803628e40788001083609143128a330a6202d41b284f30a160b841f8804f0fd625fc535857900c628da027c01b048a28e4519853106ca13cc000841b05c20fc4079824100b6091c11d83f700d20064000841b003628e41b282e107e20fdc1228a330a6213cc079824100b6091c11d805301b229bc0ad805d009d01a64df806b00d215f40ad80db14dd018e5ac81d280bb105c519405b899623a2027c41b0582027c04e805b08c216aa00dc0f10012161c71a8e25003237041238241003613340278a33194235646f48a6b016a02f451b8dab17722f3446983d90c5602b43bb8c9911ee017461e822105ba19b45188c510982212c07f80c91caa02d45dc83d90c5602b4005877719321c1447b8513072a018202ec063006628c2029c2c1013e2b1a028ca5d142628cc59f84cd00c6000420d8247048a08ec12081430fae0eac07d8973063e067c4e6404f816a2ee41ec862b015a002c05e88d3179a1ddc64c8705009e03c400d84cd00c6088464a82cd187a006400080091462212c4fa841b05c202bc1f8805118a22e8c1bc866d08560904123810d13d6064c0c78b49142639546f4823b00be161c71a8e251b8235645358a371b562744030889b00b221c4362405181e21334031884b016a2ee41ec862b015a02f44698bcd0eee32641108c95059a30f400482e11caa002c38285871c6a389400c8dc1048e08ec0008625124e24b443c82cb127216ac2e48c5117460de4336842b177237a46ac8a6b060a0bfc1838a371b562c444a0896100b20182027c01b098228c2014c7e50fda291200dc01b013626fc027806900d6284c00d82bb048e091411d824114d628dc014805f02ce226c27388710d8a01e2027c9d114d628da014c07f1041006e00d807d09d600a45358a368053284c34d401b80fa13ac33f8001083600645198a67014a01f45198a670a4a13ac33f8245047609041c880290036008405089d30e9a066a00dc021003602f40608a3301e2000420d82450476090450989010b1a21f41d682e100de0fc419481e7009e03cc02881c68053284c03e867f09d603c44808019072202f40608a3314ce149400480010836091c122823b0482014c519805d05c200a2029ca3705c20ca41f8802906660314149887d13e201ac07981c70a36014c228804f089a05840198a68814b0ec41b4835310be1592028c51900a10286519801b0426029443e407d817a284c03e87c701420da41b2835306b9028603e82e10f86000420d80190c4a0ea402d83b3011a02cc00c800108360ea404683b300fa284c17087e90f8e1f0c12382450476090405889f510b2028420d81f701be0dec1f840b188360ecc01480b0816728dc4e88a3700520ca4199804b018a1964149865d0c5a0a7c1e78b410e790286261810d054d01f60598a1300fa0b8405089d1016a0304000841b0032091c122823b048212ac4bf80290666)))) (q (q (ReplayFast.packedGroup 6 0x7b605f85ac83d728cc3a389f5059e208a0f4c61b0c3220620f3c3bf0449000612d800083cb05a4096417784b6049c0bb400180022aea0f0c6d7137d033634480cc83bf048c09041d184b603d43b782c703860d44041828e800b26fc0024125886a15da076c0ed037210a2066c6d90199035e12b81d080a7049406b4047946a131c02382f500a5042e29d81b104e2042c10a847a83b7049c1708047018221ea0ecc3f91171006e298801a807b00f45b440e78dda039a044c40b058e02220ebc0ad0015074e20483ea83a3097c462412996722aca091cbb90245017664588490792017409441c3894e070a02ec05d149a25820e5cb4d052902760bd809d01e506360c68db4838f0b1c14741c3837206ec1638831051d07063f88626836b143444a41b39ab20c9a0b1c9d70e8e27d40b1417195b639540b841318d2625fc09841af9caa18a20d6ce4d0c81065e257898e8203131c080406d909601b2022c84b008905c60cb8e4d080618a40b841ab8332100a0d2ce29034906a621e872e834f267c39741a5933e38fa0d1cdcf1bc506866e68722833f37346f1400b80161c120cece7f0e69066e73f86e6833339fc37241979d021cd20b8ce810dc9004600a801081cf2b8c0b8400d801a2dd200fc01f1469014629c805081cb038407340d78862035a068c12f01a1038607080e4808b01145b740ab8abe1c82051c0ab0145064e4f18b430ee608720c8c82f0bf102261648088831f0ff41f84075946a01d40c28a3881c711140714075946a01d41a9840b05c20fe41f84075942628d451b8075081600041f6401f8576007a03ac36506d201d20c6cd631015017665b805d1969062e6ac810280fb261c4bc807c8313236406c4183830632a2037c12b00dd061e04f8db482ef07240bb418585c200042ac4183909609a20b7c80702dd05de138801904a905c637585cc82df180c14a416b865603fa081cd61020504f609e8a38820703ec08141698002332a08dc11b0d35058e2ea8037138d05765198c9f0e8e210a0adca33194215d436741538ce61e5a078cc8b01e1053e3378dc11b91036e21980da829b358c318414b84ee201412440958d8202543614149825612743b8406f893a01ba081c1031ade35da0a1ca390a621cca09eca130d350386070869f18a2021a09cc0bd04f20922098c2950ee62d7a094cad1034a2e7a078cbd5156603c404ec5750139048e5e688d3084104864258b9e814b28d415d80a4823b049c126411b93a200dc4b241098b620f041e38a6e8163000412a4051883a014204ecc9f173d025e13480b0804b1c0c012401180220ac42d280970b26142c1c74045813a0112081cd930d6503fe6c986b481fb364c366408f9436023a07dca1b1af903de50a808e81e7330433640f199822e22056c0ad192d03be0568c98801702b400540e7883e19a2072c41f192903861ec844e81bb0f643154017802e223c51c40db85c6125206cc2e5051502be0de80ae81af06cc08440d585be0a12069c36513b9034621d8a42819b1d6c542406180c228e204cc125013101fe438807e8193284413340c5801e070a05cc8670f9900963828025064902a617485c0814f16c40ae409d829a18aa013ca33194215d401340678f46019a03cc0ad001632643824061942608b201bc03706d228d4205800107d9013e202885c806f0da4434803714620184027829b024e02ec4df8bdd04f60eec0938a3508160b041f88943003e0fdc0b88a6880c328c4093804f053602ec05f88da809f28c4665803701522ef40278369024e21a44db88eb00c201e41db8bb50442034c5c48a33193e30f448f80ad193232b4420876b1436212c62880a71ac62a5c40586b500161c14215808f0d9a37046e687250dde37a4512845d1c6a395414b85870e5a28d404e8bb308160b845e98e2505a60fb46d584a70aba02fc36a843d051638f407380eb01721ce45a484588177096c267407990d200dc1b48a3505c228d4205852d0c1e15641f88079024e28c203cca350592102c518894310e6131c182830700f2183204cc1070b8501e6119894080c328d4475829714020bcc05f85ad093a0f54518404f9462049c1264037806e0da4030804f146901860e4825b0e2628c2027c001018900de01b8a33137602ea01bc0d11462327c43487090de226dc47583690fd603344b782ed146a069c3f98c8b176a013c6498ca91ab201e40058c990e0a1bdc28980370346102c1f88405179a2f4c6d58559017e25cc26681ef0ce6332c38382971bd237042ad8b39197e2e241ba8061146a10b404880c880c3018404c828a81a303441708a3481a323ac51a8af506d2102c0d383f10c7a2d64202859d14a213243cd807b1112096c0de883f0ee625aa066c26b052e04d424e81bd049602fc2d680cd05e628d2066c48d146a130451840bb8d121b6454240b78a3e29da04cce551ade25cc2668a311ab207bc2ad813b01ce2ce45a480ba80c325fc4b98e550d4e389471a8587013202dc4c680610fe2175a064c40514a20b842058af5137e0b041998329067e012c37a88c8818b102c1f64095946209dc086809481772854047855f0e3e35ec6c8871c816f25ec33c40b3824e093400c812c81332d6404c40b1909628c2057c1bf0362225451940a5946a0d0419940a194721d1c0ba8604813f2eec6b786d0813b) (q (ReplayFast.packedGroup 6 0x2d5a017ca37012e2bcc51b89e30192178c3f486990302177c31b80750b9219840c98773005e1c3c4794097819228dc2f187e90d3206042ef86370b3e19840c988c111e5021e1b2821680c73894055806280eb28dc4f18190800b01d400240719ada2e3c04f406795b62454033406d8cba16a449f4069824e0b1c36b88cc80c71ba403140679c4a161c0d7404f96ce1cc40ce83d30332161c10d4005800a29ac51a402d85d628b2008c14d030d002e21c836b01a90026374802c800f083c54980fc800b002c0048007146e019c00286a90022278c0988617042900160028a3514720b842ac80bf01821ab45764009946e278c0028a33028628dc0058a35000a28e43f985e30d5209d42e482e106ca15640278216800b28d400580c7146e001c002800b146a28c44348008800b002c51a8a3100d200145194069946609c451b89d70fe6178c35480bb00e1018e40e802d944a05c2005ca371462178c51a80630016129c51c81db05c2049c1b2840b0ab204fc55b8217031e18f405f85290a3e0fdc20280d914de03ac0ab8158801728dc003866f1b5631445dc8c3d010e01b406e80ef1462212c07f800b19961dac2158a3500c628e40168097011e19cc0fe80fb0f2e02ac6f48e250dd235640a681f1044a28940b881bb1c69018e51b80071462018c50e811d1465018e51b8007146228d4068874f141a282451b886913ae27cc0ed82e10bc62ed41b2840b0ab2085c31e80bf080a1abc03188bd118222843138987013223cc5a2806881a328c408e8a32805b0b840938139039a00b204cc0d9027e02643cc80d0800f28dc0e78007146a0b8420580c714720d942ac82170c7a02fc060840503c2004406c86ad0ecd031e08b87f3146e178c4eb8201017615bc437836911d617f40e282168177102c1708a3706ca00dc10b863d080a08b204dca39037a00c457080ba8023045c35489e303c617f43a2821502dd001e0038a39020a073c51b816313ae15bc1b48b9503d607f4518884b1772314403680dd01de30f404380ff0016332c3b5842b0ce2327c5c38ab3011e37046f48dab031606341098dc9033e289422e80110076161c0d4819d0806066410d8b671c6a0b1c0e1825b026500ee71285870349004648a802b12c1001e518884b1772314403680dd01de30f404380ff0016332c3b5842b039e19c40828c9f170e2acc04781271b8237a451b85e31b562ed41b281fd01f628d433982e10816076c10b87970ab218f40c783f7080a084c05f809b146a0b842ac80bf1b8236ac518884b1772314403680dd01de30f404380ff0016332c3b5842b039e19c40828c9f170e2acc0478bb503fa03ec339879704260d9410b8405081618f40ed81271bd228dc2f189d7006e07ac11685bf04da172413580070b7a00ec6ac814d03e237240cf8a2508ba04240ed840b06ca049c29682c90022082c39f810701c6031c23c41099c6a06240938e250b0e069c56d821b044e3924423802b0006245204dc17505c2156405f83650816063c10b81db024e14b400b809b1132183c39f839b046e0424184830b02a905d671a8175094e04fc06c86ad156e03ac27d852914de1b24115815882eb36ac71286e902e228940cf8dc903e235640a64105823a28c2046cb670e62161c0d54009946609c40048401020900263f98a370bc61324106859d001101c651c89d70fe61aa413a81e30b92002430b88fa801328e40ba8a330362275c00487510cfe1a8a002c53103920d9441e843b087200144df807103ba093a004c69313c61fcc2f187510efa07cc0048209021a023424d85bb0521073e518811d1465071620281e0827f07340e780d8820b0b842748217017e0d8c09f8271018226fc0e2810504a207542be422d84da2cc20d2c1a7034a06ae0ce821b0355055e0ab822b807609820b8ce250b0e05c2034ca370bc622fc2cf847d0b9222744528068842f0b8430342158fe62d620d7c8471c921cc40d78214813f356404f416f8fe61a4c0b74183808a060a10ac217042a0f4a10cc219035e085420182170b0e3922113c215042e100a074c1bd01d2160a111ca090a6d0876724821c813709ec29384110135088608e8c9e843f0b84528840b08020fc20b8c72d02e1031e26382e11132183c063416f84ea05ba0ddc127037a096c408877881070d9c0dd808280db03740368a30835f393c0d7421d9c9e19020cdce4d0335086e72681ae843338ac71c40fb9ac603ea10bce551605067672a819c842b395437141a191da068207ec0fd0341084e2af81a0842323b4390420f81fa1c82070c0e1059903fe13482cc813f027c07f41b5836a28e20efc1df146104060808a3082430484518400d801e00320a8c15109460f12106ca3713c62cf2105c1cf039a004614780111555072e0e58a36840b00dc4e88a13132d00b60168481162d080e0958019153108063a387a10d1907fe24e843f0975074e17083f703a501ce51f807281e3322c5188bb901ba31440368c93024603c20fac30f0d7107862ce879a808b0114518413383c2238a097c9c5026604bc05f81f480e70b8c039409794620374628806d012e332c08e879c83fb28c44258c51187a332c08e897483f731440ef8a3081e3212c07841f9817a1582028c4bd00a107de51c89f313a221a42b241f588162cba0f9c7f30d2611ca0f7cbdf07ad) (ReplayFast.packedGroup 6 0x20c0858abf193e1e5c3fd881d15662894427845d03e2372448a803b007b1b5c0e340379462000c71a8a35098e14b41b2840b0e55008e5dc80dd000a322c0568bcd11a6011437b81d7187a039409b8a31109602742158a35081619cc6f480231b82000c71a802714d628dc6d5813d1996047402c8c9f011e04846b7804100ae062c385862f103a2b445128b8f08ba07c46e4891500761b5c0e84023806e0d940018e350a5a28d4164840b0c1e11841d4840b05922ccc2ac804d088a110c232828f00460cd201bc03d006e28dc5358a34807b000c71a8a3514d628dc4e88a3101220eec1b2852d004e2b2c3a981bd04b610b4093826f04f6093c40884f90cea13fc1588119022a12cc2518195010a1b24582830312a5000e0018009946a29ac51b400380a6000c0048a3910d200144e888bf1b5628d433980271bd200a45dc80dd191602b45e688d3008a1bdc665876b03ae0c9402d8d6f144e19bc518801f1ab20c4455f87970422004442781f1044a289422e808d122a1b7c5b08ad10079014e5358a34809f00146658d6f01e235644274043977203740028c8b015a2f3446980450dee1dac3cb8d59157d00f60028c8b023a327c0fd401199960114559811d02b900260048185146900260de8009000600f4008850907f20d6c02483a307e10046008861b0ab228d2008ca37037a0d942e78a3112fe0eec51a8753024e021c13b827b04de026c46b88c5067612d400889a309e6012c285849f166d00f60138009019a06f400185f713fa096c518811d0ea6049c12782770c3600f451b804f044627444348a35141a26e445f840b03de199c59b810d00860dc42768710809f06f412d80091462093c05f80c10c3628d451b8365003e087c0364043917e28dc10f83f1052a10145ac817d02fe16a403e8992807b0fe40438a348013000c0048a6b146900a651c80270bee201430c80c900c2059c5098759008621dc43a89c901ce00a43e24011946a102c1d3894280132ee406e8005191602b45e688d3008a1bdc51b8027001204f4665876b03ae0c9461e8059011e28e44e88869117e37a43378dab146231440fe884b023a03ec64f8a351ade007c3398153171e0c4410881f10366089436f8a25122a11740464009946a061451b8011007a28d43378dab004e27f4004403d946e0d9401385f7040a274443489b9117e28d420582170c7a101451880b3024e1d4c0f7827703962cdc25b81790b521aac44e89928023004451b8a350cde36ac01389fd030a00265e688d31772001402c8d6f191630f407280dd015a011437b8bb101e6206c33981d70856023c0c58211146237a40fe8089171e38940f8800880232ee406e8005191602b45e688d3008a1bdc0138a37040a332c3b581d7064a30f402c808f13a237a44fe8869117e28d4339866f1b5635bc40d818b042228c462881fd0112212c08e801f171e389464f831103e21ba40d982250dbe28940334003946a29ac0018dc1177203740028c8b015a2f3446980450dee009c2c381d7146e36ac09e8ccb1bd21dac1928a350ce635bc02d8a310082007c3858d59157e1e5c40e8a2508ba1cb40ce84030332086c56d8b671c4a24546e481f1109e096c093811d01ea129c64f86b10ff604a2001c00314d628d2005c1bd06ca173c0058ab7006214a421d845308ae26fc1e1824f07ee035c51084b509be268c0b2815f0a91000e5dc80dd000a322c0568bcd11a6011437b8a350ab205a43b581d7064a28dc008800300b635bc4bf8de91b5619cc0de80c1017e2da402787971ab22afa001cbb901ba001464580ad179a234c02286f7146a15640b4876b03ae0c9402c808f1bd200446d58a37007a28c412d81270006356408140418816009c6ea8dd7109225845a488dd08c2015c439811f00820b2c1af80ca8023009c51b803713a22b2c4fa8a3508160d941f383f10c7a030405f8405002225fc5288a31003e02244648097141a2d643f8865d0b42088c01380cd12fe01fc37f86f90bf61bcc2a785a900a5025e0368a368023009c51b8037000a27445658365146a102c0c78de91772037464580ad179a234c02286f719961dac0eb8325037a36ac6e0858700b2023c0c582131462049c3a9825904f605440fe881d002228946e4845d122a1cb45b3821908b22ecc36a408986ca102c1f883f707ce02fc060818f037a03642168b710d5a04ec07685290a3e2d4c08684a10232231425a894313460b2c0b08953125101b6002825b024e01b406c80f5094e031438d406d8446009c066897f00fe23242d0865d16b21fc437886ff0df2169c4b985fb0de626342a7817300a701b413f85c680232f345dc88d300b23564008404f9b820cec4b08062807b06f412d84a7106200f441f40039b82000c0314027804e29ac51a401b946a0b8451981b70035009e0138a31146602f409640279b5602640028a37013e07dc6e08d591772037464580ad004e075c2898a330aea32845e688d3008a1fec0bd80f71472284c0298121116e040c1098a350ce637a4518884b03ca056c0088dc9012e067c512845d009d014e6288122809f28c4519803b009e38d402980470111027e519811d146100261128008813302640c28a34813328cc08e8a30812f35bc6e08d59146615d46508ab3084a017203ec07d038101766e08915069e017410340758b32))) (q (ReplayFast.packedGroup 6 0x6f428682910d56199c13b801e803700141fc835b037a000c174802d07e216b41d189aa800328d400080028033000c5198271146a130400d400b86ca002a006c0c104b6003401a888102ca172a005ca310052002c0898111021e0014114802f00321d4a017c0290016043c0888113045200bc4404029946a000c248802f05da12b43d38029088e26fc50080028017002c518403184ae2884015c8d70a95002e01b802f037a0014176802b001600dc0178003037a0bb42238449137e00c41768003088e11244df803704ae288446b88a88063092c12a826f11ae01ac51a400b876a140c0188019001500c60de803104ae288446b88a8806309541378b25045100ae01b802f005628dc00182ed0076111c22489bf006228cc01c82571442235c454403b8006200451a4037805e00ac51b81bd006e28cc12d803b007202da01dc1bd0b9d00e600181bd088e11244df8011049500de27f8003037a148427c8447089226fc51a8a01000500c6002817709b500be09a8002805729ac51a4029828a003c0098916804f000c2198030802f28d400b8003004e28c43de8800804f000c00b8005146229ac40084330c3200bc2008086802f29ac00b8a3080472e3c339816a804308940a781a2803f096c09a80b10829005e0018a3509820b8c0028a37147221a44eb89f30282178c50e86a3094a1ecc51981bf0a8e25544b3881903d209ac06080bf154a2d0c5a280b90c22127403a8a37000a1724435847503e9001651a8005003e000c20c82e303f1001600b8005147228d400f800311ea01940694017803e28cc0458a37000a28e44e88a350832000c17180a911ea02f4139835507ee1e5402881b10a921a8441b856504ae235c51d867f014a005a00fc01f146a28c40148003006629ac51b401f946a29ac0018a31025628d4260849d05c6263c0ed801f004210dc466401f800a28d45188a37004e37a46e08d6f1b56332c5dc80dd179a234c02280ef0052028464586f70ed6000c26082e30ab6007c59c8001193e1fec559818b0ce6076c01181fb15a22e3c0f88dc9033e28946288123004a1c6440d81a11c6a161c71286e90e5a2b6c0cd8403033206b4724805d108d00a60148a6b146900a64698bcd1772037402280ef187a038403c8003146a28c426082e30ab6001451c8a370052007c59c813700560474509811a8057327c0c1817b0856016c6f485871b5612743398d6f1b8204f466585b903b62acc5a482930046062c385881d010638d4512849708ba38943968adb0336100c0cc81ad1c92211c48a8dc903e2356442740299462009e5198003146a0006000811c8047000c24e814103fe23fc5324021824a000a00ec2290491005e2c78a35007e1552005c365037a173c18d8b53076a14a428181188013000c1748491032d00165188003146a200450081db03d9000e00182e11469000e0018a6b1469000e0058a370006002451c40038016009c51b8a3913ea000c010801d146a28c400281bf03722a2c36e836911e2085c11e8243137e102c1608943060a0c1c04080a6800b002c51c8a37000a009c09e8003146235bc6658dab146a19cc00b80430cde21a44e888bf144e013c0f882251772037464580ad179a234c022802500b602ac6f48a2508ba0a7c526812704b604744288251193e186c13b8b37009607ec0808ad11c6a02345e48914802f37040058027146e04f46658bb901ba001464580ad179a234c02286f70ed600940018a3100b636ac51a86731ade356455f8797042637a4526811d03b6327c3fd8ab3109e07c46e481a3144a1174628812300ba023401d80691c69002e0058a6b1469002e5da800b030a28d2005ca31146a28dc013800b13fa0224712866f000a000c3398d6f1772234c5e6804501ba322c0568ccb004a1c646d58de9149a161c6ac8043006e02ac71a8c5101e21ba4427872d03e208945128adb0436089c7248847122a1b7c5d98ad103be02cc64f400b946e28d40438405000a000c518802b06ca102c31e897f0ce635bc5dc88d3179a011406e8c8b015a332c01287190dee1dac0de8dab1bd20a7c6e080230016005c71a80f10316018c6eb85850cba2d644f786ff1119008e6e08a37146a021c2028005000628c40158365081618f4528897f0ce635bc5dc88d3179a011406e8c8b015a332c01287190dee1dac0de8dab1bd2009c2c389f50112356471288c9157e19745ac879713de09ac109807b0dd224f42738023146a156406080bf010e102c26382c906660bfc0748aaa804738d43968c5101e2048c42781f11b92068c5128adb0436089c724884704420172008ca130235000e0088a39176a000a008c003081e00240ec8a36801302f43008027176a02f43028851007204bc51a40038012008c0208005004e28d40018e35146219cc5dc80dd191602b45e688d3008a1bdc0148ccb0ed6075c192805b1ade28e44e88869144e19bc6f48a6b003e011c2058dab117e0c4402b80430022020c0858d59015600f464f884f1c4a07c4374822503f628945688289007501060018e35146200de51a84c70592102c0438559008e0ccc17f80bf0e7e03a41a34023977203740028c8b015a2f3446980450dee009c011803714721b84665876b03ae0c946e080031c6a37a451a867314d6102c51b8dab1ade016c5188041008e015c6ac870b0c5e) (q (ReplayFast.packedGroup 5 0x4009802b018202fc0618ccb002e322c01488d31772000c51a800d11ea2f3402286f70ed6003c0058d6f05d237a42c380051462314400f81410982206c5528e25000e28c451a840b0031001e61e81fd093a096c0398025171e005471a8c9f000e1ba43968023142e28a407c8a27015e257c00e827704f62f9420d8a53001236ac01781b300421874008801a804729ac51b401b95b6211c10e8022801328d4526862f08c208c4001814116a6130417483f1004e21cc19688d71672002405140198002000c0a08a3512fe0ba401580c1017e130455280c3001a00141f88a53080a28dc07c8a2714a2006c4b489670b360062015c003146a0034174840b07cd00360018013146a0d8c006813514ca076c5184013800228d40098a6b146d001e003802a804300840f38a36805b000c1ff80b517360fac1708a34805736b451b83bf0155009e51a833d12ad0096101811c8047009c000819a803f005c0784015804601c2007c02500b500361b1835306ca007c51b80c307be0f9402a83e106d226fc0078031001a0da41b28031005a0154030802a801b0014006839d0b221b745148a750bea00544af8967146a02e40da8a31098216bc3c387ff00e624b2018c0b5000500be00b8a370026332c07886731b5607c46ac884e803302e400c4027804e100a016c1bf01a500ae0a3825c8053005c6458bb901ba02b2013c001033100360068a38803f27d451c401d80be28e200dc8c9147100662868a38802b283451c401383ee0012008c6df08b5003651b89d1117d002e4258a308013057c0b28250800300045b28a34800328c451a8003000202fc50040018002000c0a081bd05d2002c1b28027146a1304006803316a600240018a3501822802004c5ad145e0024225850309fe004430d801300060ba413d802b0451004e128826b00622d6450c8579127500460e9801c801b000c0a0800d0b5a01ba005c001000606f41748a3706b614241fc8049145e03041f983a30009000600580050002004443a80b912b628dc15883f9012500460008015002600443cf8a328023000405f8299002a004c00289f3000605040de85f70296007c0008015002628d43cf8617000202fc0de80030282052c00285f706e627cc00b84c10032012c2d4801b029201bc17d8851012a033c273801101be01dc51b401f8a1a0a44355879f0ccd006e00080bf06e606f400181410296185c00c816d0006050400080bf09aa036c30b8373002a004c174800b0b36006c4e883e90f0224ea00dc66b146d0066002834507d900060018a3500020a5c2d68800800328d400c801b146e01fc0058005017200042fb89f30006) (ReplayFast.packedGroup 0 0x88af005900060028a31000228cc01280028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40400500000004000a000000004000000088020000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40400500000004000a000000004000000088020000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40400500000004000a000000004000000088020000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 77, 87, 91, 122, 157, 159, 174, 204, 206, 218, 226, 229, 231, 235] 0x8a40400500000004000a000000004000000088020000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
