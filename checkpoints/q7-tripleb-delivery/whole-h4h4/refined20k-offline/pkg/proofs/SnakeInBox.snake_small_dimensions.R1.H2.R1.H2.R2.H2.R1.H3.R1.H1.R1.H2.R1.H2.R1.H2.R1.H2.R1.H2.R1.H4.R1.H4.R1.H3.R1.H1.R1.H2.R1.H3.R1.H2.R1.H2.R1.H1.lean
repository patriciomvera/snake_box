import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1b21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1742a845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d2394718c5)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x107145) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e31c61847)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc29833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe616c29813) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c31827) (leaf 0x12b826))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436869) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc2a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0xb615c29843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3446784f)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21642a819) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e2444788b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c63897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x106605262))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc568a9) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea1742c855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43d86d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1c22844e821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742d84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19626c45883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1a233c668cb)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1c61ac33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a26c4681d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc21642a849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744680d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1aa15422815) (leaf 0x11e80c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742a84d) (leaf 0x12681c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744c895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1aa15429845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1a22c448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x13623445883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xe615c29843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1a433827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744a81d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19631461883)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11018f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae1642b853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e3346588b)) (.fork (leaf 0xc217c2d81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1aa1642a845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233448851)) (.fork (leaf 0xf21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62cc51883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021842e859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de3ac678cb)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc598a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619c31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744d895) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0x122814))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0x1aa1742a845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f841) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0xc21742a81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61ec39833) (leaf 0x134838))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1aa1742a853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d42a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc59837)) (.fork (leaf 0xb615c29813) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1a433863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023fc778df)) (.fork (leaf 0x13a2544681d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1de1bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c45682d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1762cc5583b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b633c668cb)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2644b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1642a845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234466851)) (.fork (leaf 0xe21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca35462845)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc578a7) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45689d)) (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19a2444688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x1be17c2781f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac668cb)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62dc59893)) (.fork (leaf 0xe615429843) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c31823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642a849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x20220430841) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b43582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa15429815) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc758af)) (.fork (leaf 0x12e25449883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239454869)) (.fork (leaf 0x13623c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1b43582d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da394668c5)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1a61cc2b853) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1bc33863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5)) (.fork (leaf 0x1ba2744681d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2d853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xb215c23817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2540e815)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1d42c855) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10e1d1)) (.fork (leaf 0x1d21e434867) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21642b819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d638c658ab)) (.fork (leaf 0x19a2b44688b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842e821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62d459893)) (.fork (leaf 0xae15429813) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac33863) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1101f7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10f1bd)) (.fork (leaf 0xf21642b819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762bc558a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b839)) (.fork (leaf 0xba15422815) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2022043f861) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae31c61847)) (.fork (leaf 0xc21742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xea1742a853) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10d1df)) (.fork (leaf 0xfe1ec3983b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1bc33827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b616c2984b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xa213c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19226444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe17c2d857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac578ab)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe616c2b853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ba2844e88d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x106605408))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c45682d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1742681d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa1742c855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xe21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca33462845)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13625c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe17c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c668cb)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc598a3)) (.fork (leaf 0xb615429813) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43b839) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619c31843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21842c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xba1542681d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1aa1d42a853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x6604c)) (.fork (leaf 0x1422744c821) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1b616c2581b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61d439863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239464869)) (.fork (leaf 0x19623445883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba354668c5)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2dc59837)) (.fork (leaf 0xe615c29813) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219c23827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a631461883)) (.fork (leaf 0x1b61742d81b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c437869) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe1642b817) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xd618c2582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1642a815) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xf21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc21642b849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13a2344580d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021842e851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1b235c6a8d3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc59893)) (.fork (leaf 0xb615429843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619c31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e47b8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21642b819) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc5588b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2022043e841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12222408809)) (.fork (leaf 0x1ca29451825) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0xc21742681d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea15429845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5602c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x124898))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda17426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43584d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d42a835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1a616c2b853) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61742d84b) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b44682d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d633c668cb)) (.fork (leaf 0x10815d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215422815) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234466851)) (.fork (leaf 0x1d21c434867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1742d855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45689d)) (.fork (leaf 0xb215c2a819) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021842f821) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1be36c678cb)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe615429813) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be344678c7)) (.fork (leaf 0x1c61cc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744a88d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde19c2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1642a845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c828))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1822844e821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742d855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf616c1d81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33857) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe616c29843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xde19c31847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437831) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xea1541a815)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xc217c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1642a815) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x2022043f87d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1101d1)) (.fork (leaf 0x1d21a433849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21842c857) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca65588a8c86433eac19043278a061732192cbad0ba90c8e37b88d513cd0c2e1858fb486430c2c7d9431f91be240a18ec5d7171a173218dcb2b02c2058c4804319859e2e2c165415d964e1e740ae879a862f17842e943158dee27a2189cb2b12062fc4480430b9f5e06647d8430391b6258c450889e86032044407817c85fb237c4f342ef95f62cf2176c80d101605f2174c77515190b96594882f17d2209a16ccb270f362f743cc42c795e62be459e42a7964a21ac15342c397b22cac3a1817d11a6229c48142bb8a562e8429642b992b2286c4f642b592c605f2159c3d9173e0f52158c80916610abe0cc8612855b0c2416a429d964e21ac3bf829c8553174459842a7964a280437b8720853b2c9c3428a9f0f350a6659386830faa1e8a14bc21d05a90a5623b847303010a4e56f8aab16210a465698b30851f2c9404b82e102110a36497892b030509ce50b8a1d167909c609c813b030109be2e6826d883610640bd426b965209fc5bd827a84cf103c206817a84af3f447f041ef83de38a212ac1ef1c4d094e0f78e2484a307bc711424f83de38820cfc19f1a7509360cf8d388497067c69b4249833e34d2123c19f1a6506ee0dd8d2c848b06ec6954243837634a211ec1bb1a4d08ee0dd8d24838b07146874239838a343211ac1c51a1508be0e28d0884470714683420f801633fa106c1d5195d08260ea8cac840f0754655420583aa32a2101c14f191907260e48c7c8403072463d41cb839631ba0ebc1cb18d906d662f81d7036a31420ffc1d7189907f658f868c83f727945fb89e883f302bc276812a83ef256450d89e283eb10540bd41f38b020d541e841f18fa21d243d0407380e605ea0f7ce1d0002387a0f6c12b005e04c20efc08d0109074651c8a3b02f9071e6428c8701390716681818f1a0906ee6908d2303131d6c5948189165d06be6888b751a25069669e8d3f034706bc3bb8b26833f34bc0c98d30833b33c46778cc916e2332a005c00b19be33b2005c1df0346075465881bd1946074464981c91906071c0cf81a5037607140ce800b1fbe3f74609400b801630820cec19d185d07160e28c38837706ec62341a5834a315a0cfc19f18cd071e0e38c74834707540de814f0392072c6628cc7196632d46578c9f194232546478c7d18de07b40da81a3189e31446258c3f02a230f20f6cc5f023e31620efc1d5037a053c66d8cdd1992332c0ed8cc1195e32846468c8516ba321a0edcccb199232cc5b58cb483af075c61d818b1879075e0d18c3e83ab32940c88ca6837b053c0e88c90829f07540eb81bd036a068c6308c6318b6313c6288c4b187e053c61e41d7839631c20eac1c918fd07460e881cb038e31ca0e8c1c91901072e634800318d5072663b818d18f1071e0cf81bd18c9067e0d2819f18a906960dd81a5188906ee0e281bb186d07160e281c71fba3f6c60841c78016307a0e2c19d185906f60cf81b518a5067e0d2819f188506960dd81a5186906ee0dd81bd1fb63f6460741bd801630720ddc19d185506d60cf81a31881067e0d2819f186506960d281b51fb23f5c60641b58016306a0d2c19d1851068e0cf8c31034606947ea8fd3181106960058c1683470674612419f833e068c7eb8fd51815068e0058c18833f309c0cecb211845002e58e8c14801300245e1800a833700245e0800a833300245df800a832f00245de800a832b00245da800a800f00245cc800a800b00145a68006832700145a58006832300145a48006800700145a38006800300045a28002831f00045a18002831b00045a080028317000459f800283072c8c58f8b3883032c8458e8b3682fb2c7c5918b3482f72c745908b3282d72c5400541699572002a0b3ca2900150596512800a82c7233c00341619196001a0afc8c7000d05763b2800682b71d8400341598dc6001a0abc6a9000d0556353800682a71a8c00341518cd2000a0a7c6670005053600386650009051600386630009050e0038661000904de003865f000904a6003865d0009048e003865b0009048600186590001045e0018655000104060018653000103f60018651000103ee001864f000103e631d800881ef18e400440f58c1a0022079c60b001103c62d2800881db168c00440eb8b42002206cc4ff0011035627b800881a30dac00240c586d20012061c367000903061b28004817f0d8c00240bd86c2001205dc35f000902e61ae8004816f0d6400240b5865a0002059c3250001027e190800081370c540044099833a0012044c19b0009020e0cc80048103065c002407f832a001203ec193000901ee0c8800480f3063c0024077831a001203ac18b000901ce0b4800080e30594000406f82ba0002036c0c5000901ae061800480d303040024067817e0012032c0bd0009018e05d800480b302e40024057816e0012029c0b5000901360598004809701fc000404780ea0012022c0730009010e0388004807f01bc002403d80da001201cc06b000900ce03480048063019c002402f80ca0012016c063000900ae0198000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8f420b8e0c847b0f7c70d422f84aa08bc20b8e0a845f0f7c70c420584a6081420b8e08840b0f7c70b420184a2080420b8e0684030f7c70a41ff83fe092c0e58d19048507fe0d28d4483af075c124823d045e345a0ebc1a51a85071e10283c3038e08040eb81ff07c113f62848b2e86ff28dc3a2880109390dbe1b78b2884df2cc42fb826e81530634054837e89f706b41f144f9965e17dc1fc43b58b222a22064c001076902160c680c9015202121cbcb2715321d443d04395850a05d41cb839486832cbc55983550a5d0c6e0c783408607000418141f183e22c9a103c2e1052d058e5988ae3146a2b3a0b0c1611656058c103831a89ef11a45d0846a877f037c0c680ab0806089c1df44f580a601ac23341e588da2d8c23341e3964e078c5b981e489cf2cc42eb8b910ba10cce1998132818f064406344e38baa2cc226fc5cd1661135e2eb8b3089ab149459744d3905a2ca2266c8291651132e4158b2889931e8c59344c78002227a0ccc1991611130e0cd86328213042459244c18e422c9225fc72316490cc60008330897b000c35544bb92162caa25ac909165505b60c7816c8967065428044b1831a0212081c103164904360868b24820b04145924107820e2c92085c10b164900d60c5803486db00141b644a98a4e2cba253c52f165d12962968b2e894714ac59744a1832e169a0f4c1e9164d127e0f18b2683cf079c593449d831e1cea13cc279165109ee13d8b2884ef09dc594427d84fa2ca224dc79f164d12663cc8b26892b1e8459344938f362c9a247c9031655122e0cd8b10890f241c595448595a62cc2240cacd166111fe56a8b3088f72b445984479959e2cc2230c5cf1661117e0c686ba88bb14cc29c8b3a846b2c9c3ba8a9f0f3d081e5f9890680930124595868b164d072e11a820719f2067467d8cdf19c6333c0e58cb301d232d2103ccdf040d116e10e830505ad07860f08b2688b30e0c1c4817a81cb0394070817a88af278c5f989e8889735c43ec8d7280130024312863c88932a245fa8a8087c30f8462e4207840e339a1e4c3c91f49111e1e48fa2838f071c64443c387863262222cb29015e0c4413a443f920a2caa21ecf7f1f0216445974439831a102c1df44339b8a20ec6e344279dca26947734425940200dc4f288e102f910864858909154a1a2459380491649107e0f68180883b23cc1c289e488331f9c10c8183000a060220bce03061e3802208cdd31baa37146e38db9172a36c2207ce9312623a52206c82516510fee592810516ce040a1fcc3550a5d0f9e0d682df05a50f9633e890287c70b9c166431d848208fc0bd420f863a2cc2104c1ad0599080e3a18747164e0bc401d81e083b71e3c3c8817c83ab14a459741c5831619ca0dec78b0f0a05f20bbc1770ea22c9a0ddcb2b11ae2a5c48541af929e252c0be419f952e28cc1d5414f88ea11c459d41119d260fdc74a40ef93ce2ff44f1400b835e0f8c0cf81bb0392347c0e282090406002c0a781bd03aa33fc68081db022232d46598cf119de321464380ef0e022c92088cc8d1942083c6598cef02223252107ccaf193a32b46618cd719be33a2101c203197a083c0ce8cd28413083c0ce820919ae33ac0058d0087c706946a441af9aba356c1f18d4b035e35321f1c1c91a3609141268239834a351a0e4c23907c6081c67581c9041233621f1ccfd040e337c67342078392335466981db039706d465c41c9836a080c65f41b5840e0f8c1f281c903960f840da43e5838e322a1f1c3c319350f8662c806118b50f7e70780071c210f7672680051c9d0f3e72d88f31cb90f3678b84f11e290f2e5958f77154e3dd21e4cfa1073a3e7a1e3cfc103363f0a106cfc900123f2a104c203198608341e181bd193d080e10483c7038e080a1e3c3c319390f167208b2f06ae38fa13ac27516510a966e282a51b8d0f0e64a80b1192d0f066778cf10e5a1cac0c143bf811e02121decb2b11c2280433c890287772cc45698ad512c60bb2189cb2b0d0a280418943b996562804595868511b6240a1dbcb3115c61fe456943b5869e0e0c19843b39eb214dc7ad43b184362cea1b8cb290c060dc4594836f075f029c0c04371965205fc1b843ad96622b345ff8ad283eb10440fa427f84fe2ca21d5ca8317c62a2a1d4c5d316610e9e23180b908d10e965178a3102f90e8e3ce8b26874313b41cfc05b07a10e7657285e316610e6e43782f5164d0e663938b24872f2d7c1304395850a05d41314393846606fc317830505950e462f2828904bd0e3e0c2827486ff088404240d381a6035c0bd437d8a2614440bd437b8ad215b459d437987ae2d5c1ed4377926624e40c14375965e01e404c852a86e70b3416b8b9710b50dc6142827c86df09d413d807906d70a1c0c04369812e04121b3ca9711ba2a0a1b2c25d16b209821b1c72f0e622cf215ac96505690cb646d817c806f258c46d89e4804b00dc5938b2b153e0092159c6f112ca2792012c025004e00fc2768363004a13b401b8b27165600fc013832d05662cba1b1cb2f06b316041ac436191ba240a1afc28d12090d766bb8d8c86b737141458dc686b30d541ee42ef95ea0bba191ca0106450d063a1873a867f3e240cb8f8a867b3b9423c8ee68677224c097433788021742199cb61025d0cbe75b8ecc865b1dd455888d715090cae79081951e45)) (q (ReplayFast.packedGroup 6 0x19862d286030cbf202459443e3834e0f8a0c3cb290c06061c13b465d90ee124a32dcf590c823d6a32cc305019a0b4232bc1c704ae077c225835c8cab27ec37a89e48ca728b423f465193ee2792327ce871cd239ca326c30b079a0c8432645418a822cba325ca971515093643580971649002e12b824d0c9e357c30a864b0015193e0ff800a8c2b082c6a546099e5a143c79742579a2205dc68941c79656071c3048b250d12095a2e8c5d116550bae7858f0905d61854592464d9f7e0832325c1cb039119262c0856481af2c9406b82e700760412323c44b1a99191659783550c87160426a405180a2009401a464194da29ac0c1463f898a133c59d463d869a11cc0f2463b99e205046774639897212b206ec0dd01b627920aac155165118de02d86328c6b28b456b4633807600d2318cafd0c0a11b2313cbcd097d188e59584b509761a2455381e0837306e418483188c432c9c552874f05b1057e21f815f091d187e1a883308c2f2a5c5954615942a2caa043c0a1010d184e595828d030622b425d45cf8b9e12ea308c3ed030107c659387d10e9207c45e484c88c1f0234042460d8fa2060a0ebcdc5107e371a0daced91dd906760da819d03ad182e02486850209182612b8049038d18067398e8689eb35c43f58d728073042408284f5007206022fdcf5914da3d6a2fac10900720412105cd71041635ca2f9cb2f03aa2e7c25245ed9e7a3d322f5c8410305170e2e1849a8bc735c43f38d728bbf366c6d145dd9b8a21046e3415b8996056c20645db86a613522ebc2ff059d1756112822702f5174e6b887df1ae5174671588b31c590bae78484d11e150b7617582dd1675173e5e484b483772cac45881ba8b9b12740be45c59dba3bc2043c0870961170e5eb83a28b8311740c04381906e060a06ac0d502110c761c38381063916fe3b7877302f916f66d18db882ab20dc36c84ca82a72c945958681087e054c0aa8bcd0731117e360845e8b6f0b2c5bf82d082af1a0c21f8157074516d633a81c48b5f178423045ad96561a14552848e8b571dd43c683e3164d169e435859e888b2ca430181870889054e0aa8153097d16962fb86050901168e26a84630312168605882e48b3f1dc442d459d8cf207122cdc7870f0605f22ccc4e5019e12b22cbc77d0ef205f22cac67d0389143e51e8b310a1e2cba2c9ca2d041e17dc597458d8f122ac4540458994c2297c456874d0305131e45384c68b0f218c3bf885a89fb13f42818ae308f1160e2d885828b0b17842c1c39d08f10da659282f106d115f61a983308af72cc42f08231075115de286850b02f515d607384e5095915ce59382f102e607822b8cb3115c228b423c456f87160e340bd456b978e2c94024854f020a025a2b3ca35146e05f22aaca35117e131a2a9c8f113c5153e5018b2a85273bc419e419b93fe066c43c8292820f2c940868b5b020d15365978603030a13522a3cf3b1e9509467988f0d04a114ee7748efa8a2b3b0476d45119d823b52284ce991d5d14067378e8287bf39bc74443cf87be0f3a27fcdcb1bbd10666e58de4882f367c6da43e19b3e36ea111c2231b1906960d28d6887bb35446b443c5834a358a127cd511ac508f610084171d35080610083dd1d0908061e28201047a093c71943c5878a39c2100c3cb040214546fb43cb879214446f043c9848e14246e64247847614046db423b847613fc6d0423b84460f846c7422383be091c6bc41df834a08ec6b2418d831a004c13381de834b088c0d28d52878f1f7c1088418848b2c3449f41b5836a09120ebc1b519c6075c1e58cf6844706d411183c719c90cfe19f83c88a733d547b345359eae3d92298cf371e8d14be79b8f448a5b3c1412a452b9dc63bd2294cee11de9149e7478ea48a4b3a4475245239d223a9a290c24b1cf507be6f581ee8a3f37b40f7451d9b86375a28dcdc11bad14666e18dd88a2f365c6d5400b80163612126c00b1b0509166718222836b09140da8cba848b32dc668420d9f72083211ccfb91f7907260e48d6c83ff07246b5400b8392002c6b741cb83fe35520e4c5170472093412281cb0392347228bc1ff1ab1111e0ff8d56841b3eec106430b9f5a0c2a1e4cf9b07910f367cb8446867f3dcc19f43c39ede0f0a12acf1304a9094e788825286573c3c19583cd1e350cae1958f26882f3a041eec3c51cd9092e71d824a849338e412442439c6a090a1e7ce3104790f1612783cf07ba38bc1e28e4287bb0f7472843cf879e397a0f7cdff03dd08be6fe822e840b37e410243df9bea0802127c515049e0f7c6f984171c090f7e1ef8e128a2b3774288cdc90a1336cc280cd9d09ff362c1f0cd75048f358411dc1a51a9d088e67a81d6834b0f2c0d28247047634546798222834b06946a043cb99c20f1e65b8ccc838f312c0e342579892071a106c257041a0f1c7e3420d841a3f3a12bc25707960f1c7e243cb841a3f3219fc33f1f0e0f2c7be433f867e3e421e1c3c31f0a0f2c7bd43c3867e3e3a12ac255079a3c7a12ac32b1e55094e12983cd1e39094e1958f2884a309441e68f1884a30cac792424b849609441e28e4a84a30f7472c424b879e399a124c24904960f14724424b87ba395a124c3cf1cc9090e1218249078a391a124c3dd1ca9090e1e78e62847b08f412183c51c89090e1ee8e52847b0f3c73041ef83de) (ReplayFast.packedGroup 6 0x1ab440786a8899313245e484948eaf217c4368b3c8eab1f4c3eb82728ea700140c1427b8122043a13acb29060a09ec03c82748c872cbc32185810ea301ec25346438c862cba1b7c0fd022e1dbc3a187590b9901a6034827a8513028c1b7428385120a0c59d474d8146015a1daca990b020ed21ebc3db16ae0f5a3a4ca91155a2a323a3c801100605f239fce9306ee3a522c7c58f00be0f4239ec8df0ca11cee18285b6857323a415c4739880a120228ecb31145a14722e8cdf105ea37ba0e4c5d103921cdc6b341c9839235fa39bcd711ae62e1c6af47359d563aa420246f38de616722e6c5670b991cce16f80e7035a116a398c39d15c211422d4c39d0b521212397c21f0a0e081a395c09705e2096c5c482588ad72cac243856b09751ca651685848d3b12e434e4347868e0cc22dac8e10b6902ce0d880b28e4f296c5f68a5e8e4b0604142809500c7018c033804d018d1c8e27281ec8d7306bc35c472185be175416644279dda3bbc2138ed10a211c7e17080d305991c6e59387d10e96125238cc09704b51c5e17080db05991ba60ac86e88e2b098435ecb5f04c514764a6851c8ce7039c0dc46719b8a0a7c6e3445588a62d7c22a466f8bce130a298c2cd16da0b4a28ecae10a5d146628e85191b8a371c6de8db1172a36ba260cae314b112fe4788a8282b312fc0ac84c08a5f2cc423c8be908fd107e0fa84e5074e107a175c2eb0a61095612a8530848709542974205840a090a0ffc1ff1afd17460e48d808a6319bc298432b8cde3d0a125c32b1dd23bfa124c2490ba2092c73e4653849239e22c8c2491ced0cae195867084a73c0c12942f98b222cba17ac2f5164e0be443f8b248b27143c2c9463782de19ca065c653166102ce0658636813f02cc04f842f08d90ce65958339152e12ea2d5c7890b5515564af855488431084595418d801a063230fc3830c3d09f64b1827c87673d647ad83b30d790f7612b83dc8e270ff4270835508d504c6051813084d709ac594471191e223bc0be412d82662db4096470f91622a5c247470d95fa11ea385c5050a0e05ea383c7ff08f11c162cd885a8e072b845984701831e1b8a37fc6f70df3222c40485a68c3f141430f46ef9e02094a303c60708fd017602e80348ddb28b4570847e8dd71d6437346e982be060a373c745093909ae182826a8dcb13a425646e381be038c0bd46e1874a0eaa36fc2eb0a5d04d60ef822306ba082c6af405782622d5c09a404d809a015c12f46dd9dda1b5e3388efd0655019e033806d04bd018e031806904bd0dbe010801916520c141b7460d8faa183236ac807100a05f2369ccf1028e33ba29dce9317523a521f8c3f107ea2cea128c53b04a1133634b832d91c20cb2265c4cb17b61332368c30502611b3e0d381ab02f5042e0858b248d9b2c9c342887f0925019612d806504c11b265948daf086636e46e7465d964e1a1432e468d8df21a32363c1f717aa0ae21b5c9ed17aa278a142c28506d50a3e59280cd051d1b162f085d88177135405d84a488bb255c4ad817c827b04f409f845d04e110466ea84111b5e36e21eac3d7173a0f52361c0e3006919464a686508afb14142be46c182f6034c01a46778d2a1dcc33b81c48d7f075c2ee81828d7b14f459d46bb964a280434284be8d7327ec4f2438f9652180c1c7404581be1ada01fc03f008a040a35bc0ab09611ad63378f408d670d540f246b190ce2a8424546af812e1a9a356c03713ca238418046ab8a7e2cba354c6fd0df605f2095c12b16ce04b2353c54f13ee1142352c17714ad1a8e2348b9d08cd1a864598b2a8d3f0d240c0444f88aa2d6c227469d8a9e2792199c0550665131e4358173164d09f651a84c684f32ca413e8b6104f11a6e02a812e8d3305cc178825a8d2f1bdc346ca0113c9131e46d84c68d17230c26a455387e62cea10bc9e30aa61a2a109c213042e053a345c8ef060111362a789f708991a1e37b86ff0cfe043233ac3d716ae0f6a153cb250d0a0a9a1cdcb27073619d233fc6f70cf704ec592467582e600f2339c179035205b210cc6fd056908461fe80db09c218e20f0cd711ae6084410c8180823713b4057846280fb078403e849e8227046c08984f68c1323542e0ca0113cd15ee12d807f04bd05c60b8817902d914b606881808a2706ac0f044e39662138c289852d06f9138e59885e109c6135c11682668a5b099c2bd44478bc211321e7cb2f09aa129c03b85c085d70bac29642518c120bac128432b85d60caa12bc257088d0f262e883ce8487174412141c784ae071c1e48de48493174412445218ba214820ffc25703fd072e12b81ca834b071c12b81a48393095c0e4420184ae17440e38200848f095c0e38246847b071c12b85d1047a3aba1e2c1c704ae0f121e5c257038e0f2a28bc1c704ae0f246ef422384ae071c11141df84ae071c0ef419d84ae071c0ce423b84ae071c11d8dba887b002c28b433f887a0cfa1e1c43d078514c630485308a5f1824297425385d6094a12ac2eb1e0e0952338c6091e6519be3048f348cdb284c245466b964a04ec020810c840f06140b641b7860a081a01ec1e1007a079a0d9c1b3036e05ea334c1bf038205ea333c35b1ba50d5e1ab8b2e8217042c5a781088ccb2c9c2648bd90745120e6e282a31b8d11f623e848316750ed61da8b2e8cc72cc44048afd0901))) (q (q (ReplayFast.packedGroup 6 0x20ea230cbb908c1052e27f81d709061eac6788cef0782052c00285ae911b0674127486d9d421e6241dc409062d1fd62f0809704bd151e79c85468fe31bec354859b06fd1fbe262810a8fdb366c6d183e110d91f4676f8ef0842b35c410a8d72881f0f7c41c87f7081e39fc28043c99b36091c27f87eb07911f2e6e28dc7054a1f423d5cd4d164e13fc1e485dd0d2720ec6b8463595fa18d2290cd710f5635ca28fc0fb0d250dbe090880b06dd092628f824883df07bc12442a383de148211cc2a304711ec63f68eca8f331fb476441ff83fe1fc20e4c1c90fe108be6f4822e8f0335f43f746058c0a2cba1a1c3431661087e46a8780840f087c1034337866e2cc23b0c2370f611cce3e58b308d9318bc39945838a1e160a2efc7f50bbd18de4708798868b0cd41a242bb85762cba21ec5070c6d03463b086c880db01b406843438bc2099c273433382760cca042c08b010904be02a814b025d0cc61a183308153023c05443c9887a0f22444c095018d21ee6e784188ec321ec3b0420582ee096a0e3c1c70409220e37886f502f9220616f822905a521fe1ae83e084a727dc46f89ec836b06d4129487d8f360a523fbce9f0fed1fee3c487fa90f721cc6e740f581ea2cea43cca9b10f619b243accf1029633ba35cc8df145a192a20dc4ed08351a4e08b86b8897b1a4c25e4873886636c2437c8e910850cae1958f5085b70b6c16b483d818a060232bccc91a9a20f41ae80050cad0a5e182829690db1b241ad8dce88930be45168789089121a601d817a90cf27dc46f89e488c71394231485187fa053c27b484f87fa053c236484d9bce08ba424cf590a823d6a30bc8e9145a185a422cd7b0fdd210e5428c0515011afe2f186be907b33245928d4d164e0d7409a85d30781106e20d8462840f05cc10343378bc20cda41dc3c71ae520e674e87f6906b03a439e4833849e0d72418c049091d1ae637886b8836f03340db44638156118a072c0e50d6d20be12e8b7304bd20b61ae8da48f7f0d7420b45098f7e1422415c41709fd20a674e87f71d89209e74983ed1d2920962d780050d7d1f766b88d7303c206443d546c99b4a36bc3648db90fb9208e76c86dc875f11b42348349075d20866f18204903f0d746d28db88a5b11b402c852c84eb02bc13a481d91d2185a1e5c3cb07911a06340843e90373d643f28f5a879b0f340bd412b815e04aa40cc6a913c91a4606682e108b516d634885b4902f080473448158a021422409c8df1519201e051818085970c1407382ca8ffb202c24ec759093905765938685153e05723fdc88b10b51ece6af87b28fbf08ac40482df0599177e3c287590bbd1ece1e287b28c9b0f0c32647c5952e235c54647b386ba191c09a47ab8fbe1f9c0c1479d82e61cba2d7cdc5053e371a0b6c17302d900d659884090b5d009601280348e6b237c3c5879c8d87016c36145d785b6175a1e6c26d01910c861e683208caf1f143d941358f8a1eac09a45178f8a1eac32b45098e6a14220e3c7ab0f8a071a197c735065d06963d581a4848f1eac3e28246878b1eac1e243cb8f561f141e5443d8f561f1428b42238f561f1411141df8f56077a0cec7ab03390d763e2835c84771f143d5823a86171f1421e400b8f8a002c6cb8dac85470a8c185432185460c823fbc7351d651fc63e28d948fdf1f146c847ed8e6a3ad2027c789152e28b446b8328806b013c01a4381906a0e0211ec6f710b508063e287350f560804284853b04791936151833f0c991fae1ad8dae8fcb15040c88640841f2cc4107822d04d91f860bb8a5b180a1a923eecdd11b36105a3edc0970d551f4e54b8b2a8ae32cc44a685708fa30a6c59d441988320812383cb3115c61c1a3e7c405129a114a3e6ca97145a2a0a3e5c47b180e1ce2068c0d1013206023e4c68303051f1e516864a82f3022404081e882df05e40b7816c8cbf17dc301865f166114ee29d8e7e85472cbc7d386051f510a7e151829f03011f166c3822b1b11199e5948db11b7a199a3e1c6b51ea11f0647288eb02f91ede1ca87b68f7f140427fc4ff07911eee37a8a0111c2279a33bc6f511d619da128c51104a11ede1428181012a098a3dac46b16ca11b23d9c7ab08962c9c0f086d3026916de18280e70b6d1ec618281ad05ce033431582d68f5b1eac66f863b03bd09fe142827e8f471e8c3d5ccb301d232d23b0cda51b721d823d4c5911d151e9e46e88e302f91e9654b8a60886310c423647a399be06723d0c78f09391e7e16f82290411144e593803b0a251e7634a87988f372c9409d87668f331bd42ce411b86aa180c08d479588ee029427b4793815e1dda3c0c0e70d191dee1028dcf1bc5185e1d586168ef30ffc0bd477788c62eac232429785be0a5a1c7c38f0901174614a863d08d202940c042058ba208121e4c5d1079108be2e8822e8a3f174428f41ef8ba207ba100c5d1040108f62e8823c871f2f9423f4233871e08cc5944773873a11fa3b7caa716550d161ff834506611db655881bd15191dae03b807503cd1da6597835509f201ec26a46d1815e1b423b3cb250082041a1bfc75906fd0166236805908c51d962fb860509091b9e59889590901177e51886e68823374c20884330bbd1aae1ce8ae304b51506355854103011d8e6b887f11ae51d861ad8dce8ebf2a9c595475d9d263a5408886108eb7) (ReplayFast.packedGroup 6 0x1bf41d24015965e19fc42b885310b205bc37b8b2505ce235c089801500020044282834506a615f4595806d0dfa1bec0be86050bee180c5988b290ace231c46882230eb216a40bb883109a501b64528295086a10dc035807b0fe2227437e86fb0ace05f437b8b2505ce2164468822302ee09640368a970682204a03dcb29060a02bc0bf807b03a9044e46b816f0dee2c94173867f01d206b44728295048218cc01d8113020d090633f88e5052a235c12086b291cb239437b80b3164923961df817b0baa10f2120c6fd0df618142fb860316622ca42b383bf04821fb246bc6f7164a1bf437d8857080a10041ff84031662159c23c80b30baa232c0bd424182f6063c15a416f82de1bdc0598b2482df0e0c1df817b035a215c37b8b250df61bf41208b2b0ace19fc0c7850704321aa42d285d504fa05bc4658357052a11e420081e484832cc431585030bee100426f823f0482116244ec0971139234637e86fb0ace1fc44b18706918f1bdc04b8b248ecf100423c467f81d21bdc59282e70cfe1d9a444cae31145130655284c089df13bc00444b5887e2fb425a40c3818611422c7c4ed06aa163a3becb2505c20422194c8e906511ade17085d505a918e619e8eec8c530ff431c44098c520e142044595812e096c3ed85e108fd11863be85948833029c44441b788322e0c0db43b7966228b41db43a9966211841d445cd86aa13b42374597964e165c249440988121ada085cb2504e2042c0c041218242045c0bb85cc91872cac46184ba916f0ad4598454d965e0d542a64751870a22da28bc7a30ea104d628b8135164d1a8e00f8019080a0a5435148c190121fea3f5c35b0bba2ca20ffc1ff1ae207240e58d4d1a962e146b941fd964a01240fe462391822caa123c247038d173e2e78622844703f446340d18446034202ec01100b909e65978b2902fe09e404c85f28f0f25343f5415782ae2c9a107c20f166118d64ac86348de70e14379424d90c6093234ac7870d2900d601a8b30862f0c5c598483b8fe620ea192cb31064a137a451cb31090a300c23c44cb89962ca244acad51661024e04988a29083210444a408584420212059c389016521e656f8878919f007400c81e0919b008c00f81e088bf259422f48a1852a2282465c39d15c6025c34c40b588e6115405b846a80e728b4419402b816a00ac039403387b600cc1e84723815e1c8a464ca2d0e0d231e176849c8fdb1fb459847b395d22bac59e47518f661d42462c17702e60b6245ac2f510d60b42130c1770e8a0982326cf5d1f261932440cb2f094e2dec251466f8ada19ba40aca2d1169186e44088148987186c2614347866a0d1a461cbc7090d23060c183770d0114f629e8b30917f2a5c59548bb811a011213fc27f1651198e59889590a7b14f460386629173159c59848b789c207ca45ac39d0bc21212459c21d05be0e52457c4f109ca279a419ca9707551d466af8b271a96112c41944d58ea2135238cc2e10bc208a438c489d845217842bd413d84e204f444e42a7965e0d54321409d813a025c153424d85ea093412d489982b21832061c5f5052902e644c844f018602e41eb48ab87d20a0a454c0970d32154a03ecb2500fa22a2260c74f098122a613881068217024c085455388b2154a353cae30ace2b5a099c139026511a60178102863f2c94178804107f506ce5958a97063d01ae59885f70aee139a029c06b00a611a202ec1b300b9199e46f85c113ce2c9404986a68823368c3338dbf0821170646f85c08863108c21848a587fe0d4c0f248a388ee029409c80c69143180c23746f391e608ee3e68b2a81a31e8c12b8d67108a369411d80d1038d07c6593877103e11ade25c86b6848f091c37944b199be18ec1e243d987a62e9c1ec427796620ad423c408f811e12c20f0c1e108962c9a03dc09900f609da3f6c80909011fae2028473089d196602383d488330b8410e865886bb332c5928cdf0c760f220e3c7a304ae359c422824f06ba1fb46cd8247038e1fac20c45478e9209ca1e1c3c30a8e3d7a332c6830cc922761a584a6904f13b40f947cb926a2272308c7cb07d20a921fbc3f70c211e7e197852887df0a141f782828aa702cc0bd42a59b8a371c15285af05360fbc2a947438b2e1d0a0abc1571655044641c879f104e04442d784fe8e1b1f5424d4063850a018c0c0431186222ca229ecb3110121c32060c0c1114114de29e85371675228605b84a887cb2cac47083e48ddb1bb45984081810209622e7c5cf16551d0e3a184928ed32cbc2fb8768913f04fc259489d926e2cf2048c091021916b6595832d0b59018e048806291370bd443581048e9b04e43a64899816e02f41eb48979b9e08ba44ac83f0ea60a7a449c62b129a2cc2448c5dd111f120c34948818eba064439f483b91161e2441d48738baa1c7a0a5ccdf029508e605584f6841b08e4106483b90ca08f2099c0a502651bce20c8873038d1a5634a86f281cb0e2c072856e8d6f033c37243cd8ca63a2a136c26d0d6d0df61be83cc835306a40b64831853e09620a5cdaf1652366c6af8d4d19921e8c127814b16491e76678836319dd1d7e3af83bc8d971b2c4d1897c8caf06a43ce414b8cae105c0a5479f9cea103c73440f5835a1e7c5b6888081b3036407a431788020c5a107c5f7041e09ba3d5c10b09a220c201ac0351772)) (q (ReplayFast.packedGroup 6 0x16e65948daf0866214a22ec1d108b910de21b8b268b1b1c4454644d18c3e19a2205ca010dee1972054c40b015113262648b2682132c9426881088a2b23d447c89ec845b025c2f0822d0d31121e04b8698889b2cac243843f0d421132213c515084d162e06683050e9915e606683328a6f3af428a86388a2f215c35641b9819a06e2285c7f310ba1f220accb250d0a056220ccd711ae6233c3f3881a850f0a1c23b841888bb05f43a0845c8a03178431585030bb113de41c87f70a761402279c4ff098f233c3b188248987285c3d34437886e126a179c5e705e612dc26144bf8a0618ac114839a893f18bc38b447d965e1c2c3224391812e0e42224cafd05da1202216c62f04210e663138398881b28ec51c8a7f10310f4614a81810a6e11b21dac83f05162ca21cdc4010d890026182858109e617fc00443618a4639a42c8421b843611f202ec227044a034c0bd8459007601721a7c3eb11550b6e3878b2a855b04ec020810e8343068415642d38c5e19ca13dc13904f50b26202846b08ed0aae1a782aa858b11ac0f280b10c0a103215bc05f069e162c155c38307a109be6af844b022508ee208884c840f2a5c453836082db22641d1416b85fe0b6a08fc5790afe2cea071ca01056500c640287a0800f001c597402d805a00c424f40c98a2e105a04ec5b90eed0046216842b04b5001e0668b25057e1bac164816d0022001c16482bf02da00442c084491655001e0038925122a244441883ff16561ae450083390191001e00382c9057e18840b6801106aa1bac2788789013a23cc1c1823a813b0f4408f400782da033459282c5057e0aac37582c901c6180c59485fd0bde197c00885b90bee1814000835509e228b424587ed0e4a27544b289c315b2076c5958467152e02741c1864901922a341ed856d067205ac3e5800707e1004600b80111662142c137416d857e0b24071832505920b1407183b50c42033459286eb09e20afc15582b70dc628b433f858d0f1203a41aa818f02e2081c594888b05a61be43fd8b27098e05b40c4839b145a181433085b9081a0ad405884f7052a00f43b7854b097d0e6e1cd829508da10142e18b2a8cff23cc3b7854b075516363c486f2876b039c1da82f90b021ae459543b581c6033459283550dd613c416282c90f1228b42c683d100c20ed43308b2b0c6e19fa1dac3550dd613c416482c501c628b42c6803309aa038c3108355094e1bac27880cd164a14b420285c31655081e103854d076a2c9a33fc701056916363c4858d0cfe0ca2382c03303011a0629684a68a4b1e14409411b92b2101408d45238a46149429d8e8a8c27280437b803705661c1224cc6a10365093e3d1824e83af2cac50088d51656075c2ee828d0d02184a210c4990841044e6b38844816f02dc08947f5829e113a13ac27516511b6e05886db09da1dda3b9c09704be1fd43b9459f9116167a399c603165d16e630284050b721cca29bc34d165d0abe59d82af0a6e2cba17dc2fb060e2cea169c22b10120b4a3ecc21b0fb22c9a0eac35303a907de35481f682af2cac46f8b2716562a7c0ab4859956221ba429cdbd1ba520ae019852c8d572cc42fb840109cd01ae5978b310bc21aac009800f00d51ba643a88248d7b03a42e18c010b811aae5978b31045217dc19b850b0dc50a7646f883280d72cc4200806a82bb145c4154157964a2cac500868502ba055c374409d964e0a7404e86aa81c72cbc07180df0aee1c2c35e483181c6037c38585770d7b2cc43c48467165500a6283870b08b200a40f9426182ee1af413047c9910a216a351c40508021cca336c8710cd904964048484814f029c351411f823e04943bb44eb89d62cea3d5ca9710251e9e4fa89e88e4b197c3b246c58bee1b12375c0cd164a03a407385c1165509061208b308d4b05dc3528c0714b91aae0bb86aa864b2cc42fb832480ff01fc04181e68cff1dbc324428985122ca2310c0e7019a2c943108b2a86630cd4198462191be1882337c7a700e5122e54a8871140a2b6c24545279cfe1d74293458d91d2163232ec9e71802279209ec13d166118ce552874f0cb9188650080e90b8630044f345db856a1a5a2e1c8df0d19071647881c48b532c9c43186208b2f06041fb834b06f1160e1c4864889fb0d54597449997da10fa233c8df0f9911862ed8b2e88bb16fc24e445b8e9e165a21bcbdf09310c9e267866e859f033c07489e284d32cbc2c0850309f103d631580f4848317dc19342238baa1c5a0c6cb270d0a18820b7c0fb065a1182095cb270f9204aa09eca2d111104ae59387750c1a170a089c47308cd01ee182812a80db0c3c44582ce802b1bf400a806d166201ec5948afd10ae1bec0e886e6811b159c383407b8dee2c94173806d16622cbc00a885700f60b044ac808d0a0a13f42c183bf1151023600a806d16620b9c03d89590df60b04312861d01d20c1459785810cfe215c2b387070c06228c459839d012e1c9409e882f017609a402b407b81d206b422d406d8dee01b43b08b2480db1bf437d86f710b2215c0368b29164a044c595862b164a06b454b80e910ae005405982e70d520cb400088a70baa0b5c03d8b25011a063408a87ab020d01ee03d85528227127437581770e3101ee0898b2f031e11742818b2900f61a9c2fb832482271784454407b8c0a2bf4192406d8df6) (ReplayFast.packedGroup 6 0x1fac27a41a185be06821e0c1c907c10e9e17a886b03cd0e4e1d588e308910c8607e80fb0dea1092144c6ff1b61064e3b881a30631051e25784ac826308740548669059504be098812f030104c60a38130822339cc73f8e8702210536436860d00461ed42d7877a8223366c6648b25107204440a680c907821b4c0c9427f96520c1410e801f00420a245bd827e81a3366c66f8b271b5e357c6648d4d049e0e4c28c8da31b722ca4592887b01a2177421c856c81a3366c6a68b271abe093c19085191b4636e443d848301a10e4e3df864706410a066cd8cc90a32368c6d78db91abe1494592422f912e1e6411741f58dee169a029c0e707260c1410e860309ca1b441e180af03ea014c1d38285050205fc20f45258a4a0f143bd84390dd10f0e18280e70e450cfe2978b28841b3cfc106432199922c942e987be86073d84181414397da173a068cd9b199214646d18db9164a03440a181450fd60c82068cd9b0a32368c6dc8d5f049e1a4c3d180d086430f0436240d181a21ba443d420d9e9214e47a68f63067e08341e183208ba7174c20b87a3028a0f022b6cd9b1abe21ec44780d08833366c20c865b0f7e1fac27f448d92b211241768c07091912262f4850086bf2ac451688e905d32a6417442d98a4a122439b864702690b0e5928b270cee2cac3428aa511aa280416c874b05861bc41af45118ad22142125cf610a220c0c12585ec8a6b19cc2ed420985be0822244c5f10a490a4e7398ed10ca60a4c19e84bf1db21b7c37784888a4b36bc6dc8b290ef622443d0451984ae1e4a0b1cb3112c6058a246cb3112b22bf423d44898f861b7422ecf611e7a3d34181c5190c9907e60a7863f08a50746244848d1675033e06781f8825711740e8812b117a0c0a0d2c19d0c2a069222fcf3d08bd092e776824a8a331ad429a445f8d6a3d4a1f0c3e10a31002e005851886170c2c28c433f9f260cfa190cf93064105964f1816513c909b63208b2e801b0034136445b8ff218d21f7c6f108bd0d3e07d845a84430d3c1f741c187120702047c221011d04d6292813485e715b4179416f8dfa05ba292c3dd0a49021e043817a834b0694422452b865e14aa0bcc03b02f11b1620b887a8c27222c30946818f221e3c13b451b8016146a320c181069a1a0226ec0ab0eed12c666584b08623137444f41878622061a27ac4f50ec61902149ced1052514ee14e8b2a86cf28bc1b34293852614ec76e46539da214a419e453b8ca614ec362443999e21cb467740e181c210e23b3c4050ecd1d761fe84e50ba11cfe6e383b51b89008e01180210eb904a609181290e7d05360a2814d0e7d1ed600c801b0eb91d4e59887ff027919063a981e084a33af419e8250864f27fc19345898c8216223d8c7e50e4d1e9e15a89e48e6f21fc2f844f789ee3b1238dc7ff1661188631082d6874b2a5c1d28a828817237c205463595c618d21e6c3cd0c191b8e73986e28e1f20b443f419383261d72371c6b90e6d1b5e55286f88ccb001c6ed464f8a9e12e44f6455591a61552306c64f0dc517c61ad877a884f366c3d040a3884e1b5a02bcb290146015a2f4c5f10bd22cea0c1cb27154a1c6c30686650305024659281390121111e04b8446811b0234598421b9ae235cc10a821b03c116e62c0870e892f23cc2a7849713c911962dc8d9b082110de593860d03061a0c21b406988ca2ebc235405780d2015a29bc39d15c61aaa0f8cb2710c607c21afcb2b02b20d7a21cc0ab08710f7e73a83de884f109c29b477988061de2040c09901011e8e20b87bf0da61a4a168c2d517060b422aac8a70aa909fe594880704fd1cfe39f8b2a8f270f741378d4c8f070d5430184ed0f251e06225888d0f7d1bce6af86f28e6f21b4371853b8a763a1a0fcc4e9066507b605781ec80b7016c0fc40ad835a0b7c16b408f815a100c04741c183820142222c84d0f510dfe3c1837e830f2ca405784451712061a344c68916550f761ee88450f021cdc12747a190fe1dec358879986b61c023b7c7bf0c2a105a3a6cb2f0b0222023a2c4590b1d0cde59885f704520cda20dc5f706aa106a22dcb27154a116a3a0cb310bee0cda38bc00705ad1c3e1aa84ed073d0fbe1f783f305090d86426836087df22ac1f7439f88b20e7c0bd4199833226b44d48182831b21dc0c6445b8cfa116a380cdaf0f7d1be65958685140210fa0cec19d108a1e0439b888c8de717646b3878104de353444646eb8a4a20b42258d4c84770c2c11d41a58bb20692371cea30f311b1675187b08ca73a843d845238ca6148a35cc6531d1916462c88522845f374411746b19ba220820ffc1ff1b4d002e0ff800a839307246d343e18392002a09ac13507c1105e09a84168a4b04d46d243dd8f460f7212bc7a304ad06760ce83dc88bb1d1c22e42c58f6a0b12224c4491661091e51d8524824303f409040d181a2091a356c771110e217c42d42c992b20b22216c385085909ae59480af04d509863a282608843108459540a792b2029a277c30d09dd0c9e57686b085ef0bdc193416f81fa05ba34ac403117504460888b2a8cff232459840a981c202a21c7c38f1661081e1038b2a87330e64592467391b21a5222dcb2710c6116a324c8df0bb508ee28c823b03dd18e63ba8627953e17fe46f8a828a372ca46d8835b0a3517660ce82568b872ca46d8835b10a5)))) (q (q (q (ReplayFast.packedGroup 6 0xdc43287ff15c6014c02b837f0c262cbc1aa839880af2ca43998b29015e0c14276800703da015a029cb3115c61ffc50089590642023418a847b132a0fba01bc009006a2c9459580ad01c2198c59783550b021bdc59884ed1012014c16f81ad140200dc1df8065164a002401a8b31165602b408b80fb0c9101962cd8065080a1e540978131031e28dc24e839f08b20984282833100660dd40c04065965e0d542c084ed140207ec190841d084a159c01983a1031e1d642c285a50e161de40908065059504c6202835516562804196817d0c6e018441383d908b210f40b983f70b9e2fb41c0412f880a202416f81ad1656280446a83230a6a24443ac83810242050a070cb29025e03840568035166200245928b2b1402256418a899704d61b9a097c783165d038659280090dee2cac01a8b311652280405680370eb6046c59740ad801200d4097866301c20e1402981ad165e16041aa80ad001200d4598804f165502b641383a10e160bcc27280e70c5e05ac0568565061a049c288412f80a61b245944053964a2cac01a8b3100121bdc5008b270d0a21ac37f8aa50ee204c40ac86bb165205b40038005115a13b42578305102204bc0fa801b00a5054e36b8b2a80bf2b6c550866c80b73d241954053861e2cac0c1800506e22cba004c03516622cac02f8b27083e2cbc02f8035164e014c0048b29164a2cc45958aa50c5e04c41b7888300b61a142b0882700c2237c3ba81c501c605f2004c0090f062cba029c05f006a2cc42488b2f00122c9401a8b3100be2c9c3c18b2906de0efc098888300a62cac500868511be06cc0ab89e50d420f8420284d080b72cac46a86f912221822029cb2f164a017c5938131006a2cc40298b2906de220c004838507fa15d41df80e700b62c9402f8b27077e2cac552831305861a841f081df0cd1016e3a8815707c222d433481270afa10bc389405381ce0024182805b00a62cba004c05f164e2cac01a8b31083e2cbc01a8b3112b22c9402f8b2702622cac004819302a62ca20c9c1a300be2c9c5928035166200244ac813116560c14190848d015e0efc1aa84ed0b0208cc1cf84590a0a0d14019837082a70c84246413196562a9445383b88013068c01a81531656017c5938aa5164a0e1427081f300c200245948b3112b22cac5008685145a081c3ba86370891002627480e7070a18bc2c08b27060a002409882d103260d44203861f05c61b341ed86e5088611040bb822104b909ae603847a843f2b643e541df880e187a0d1c0351662017c1af8b2680bf2cac592805f071e068c0d681df164a00d4598838f00be2cac4ac8321091a236c13e899306d5077e59486bd052d017e01a8b3103462c945958b2f03be3ce401a815305be068c0d685311bb6017c1c78cdf165e0d542c08f49166213b477c8b251656280446f8a2d152e14742b080e31d7a1e0c6d7828101be1db44b1811083bf160416f81ad0a62189430e8a01165209ac14b811b044203a410f841d03bd044613e891d06d5037e12b8d9b03921464208884d1cd239cc35c83c1054616441978b2507ae00cc0888ec50526206c091827480bf068c1c781ad164a2cac16f80351662237c54b84ed0a62068402f856101be1a34597840516560e04413893106b10e3e16f81a3035a18bc298432b86563ce422e42759eb23d6c2fd8a6b0c45068e59580351662237c039418d86aa00ca0afca97166228b403988dd0725055e0ab8b2680af13b413a80570d3e1dda096cb3116521fe45928ae30bbe28b409686f504ed054e01a8b31145a00d40a98b2516560a741c78b251656063401a8b31076a054c4ac8a0115c6057c1e18b251656068c1da43c39662228c19080370e8d0e3e598895915c618bc23c8321071e20044018747065a09f44c7836a876b00d4598815308b62ca21cccb310ff2238419682b507de11ec30286da87032cac500843f11861a2433c86a1056a187c0c7817b08b21b0a1b1c4ed165e16041aa85b908b2141401982cb8c8609b20a9c2cb02a50c5e301838908b2061423e42cb8f062cba0afc0e90e75054e01a8317025b2ca45928b2b14022cc446f8879152e28b41db815305962bd457d86790f16057c1cc87ab038a1d241c0836309da01843de87b90b4204b218bcb29164a00d459886f50de2159c165cb310ff22b8c2ef827685232cc414887670c6108e62018238834716dc16581a3062d0e6e2fb80ab0b9906d6768833d0369055e3ba8156831b063459341498766212417f81490d350c5e3198b26806b2cac01a820f053a0f0c5dd8741165d083e2878a2d0e822cba0d3c33d0fa100d60d38b2f006a083c5168b2b11be20ca107cb2f0a060e6a0d5c3b50bd5069e5958b25034e2cbc54b84010bee164c18b85f70dee237c2008a01006e038c0ed85010bfd069e59784d91656105c21c88df05be14c40d581a7033e083a26cc4391656237c0394439897e2cba20bc41708722cac3158b2f11be067c3a044af964e21ac5958a01154a1a143a185ac882f2cbc21c85e108020ea21e4cd9b1a9636bc20b8b29164e13cc1e4443988721246593841f165510e625f8b2e883f28b431c43e185ea21ac29843c38c56237c039414789b2051a0efc35509da0f6a063cb2b11be2a7c37c4095812a0a8424880c6826b366c6a583dd1b462c9c09a81df0ef6120c6cd87a10ef6) (ReplayFast.packedGroup 6 0x12ac3468103007e00bc1e988d513ca280433d406980120104178802b0276043a026c059164e013457e8abd158a18140d18181001200341788b2f06aa129c136853f0b9616cc0e08b2a805723cc24b868701ea20ca013c009164e0bc459784d502ea01a42d885c906ca15dc0158083004e07a20e0c727012e0812045c059009a2bf4562860509da022c0e08b2f0c0a2b1459588df06aa13542818a97075507060d1826d0801068e0268afd0c0a171c1e8408b965e2c9c1aa8033165600240668229103a013c31584fa80d308c4004808b09aa16c42bd40598eea2b1402c86271655016659784be809b01341708008809b00240068b2f15fa0d5430280590b96013202cc4ed00b101362d98067009a13b4034419b880a094a0ccc55503ed04866af8120801b000c595800d0c5a2cc431788df00e5058e0978e6882ab28b43e2400d965e2cac0aa800301b610b4108831d070e0384006415596622cac001842d01c102d608a80b482571a540e24121964e352c3c040ab9e9217b2001cb2b0156038400180ab12b22cac09581a3002a115c09087ff132e014a095c1a31656000c0558121164e066c43187710ffe25640b1870700a61d3c51b8af309921aa43aa8456824304840018b2b015603843b0845b16510486597812b0bf208dc0558b2b164e066c0d188630ee21ffc001895901c21d3c55281210b52140c24a81550332066c4ac8af3158a1d5428a84c083331a9c37d84570eaa2c9c3b888630e9e0a645528ae303e22cbc2c5827909da15e40c08005069610dc3a688470a8206620aac8630ffe256457e859f0df61a9a095cb2b000602ac0d181f116521ffc57e888b02aa2c9c431859f0dfa1bec5938a9f0255068e0558b2b01c206dc59480ab08b6000a0a4c1a3164d050e50d88d513ee25044f640ab81562cac14e850f165e2cc42f086aa81572cbc25f8b3080970314382400380061e0c597400381562cac0018b2f000e2ca43f9888b0f1220ec46f85df0f9a210c1b3819f16620be435484010bee1da42c387fb164e0bd443e86b280072cbc1aa80ab000e2ca43f9878910762cac46f85df064e012c5958a97165e0d5420085f70a0614dc0e08a2d0005012e59883b702c619fc5168ae30c0a050c3f884050e92062c090850b05ce0bbc4f988af0d66012c321887c815713b459588df16522a5c2ef81d701c21fe45168ae309fa1d9c59785810eca13bc3bb846d015611d4238800302c609dc0a4818b0eda012c0d286430a5a20ac02a85610ac6015c1ec853107e60b720ebcb2f1662100459588df0bee07040cf85e109cd000e597863d0b0213b40668b2904d2140c3b4852d04e2000c02a833b0b4620dc2c441c1966217dc200835503ca106c27680cd0b0218ac28184d709be10d411f837d03821da42e8404b8a1e1c2c3b2804b0d29029643e82c4813b029404e8794838b19a416641b59662178411483a8834b2cbc2c083f883471a0c38641978b020d541eb41939da20cf4411417d9abe2c9c6a5844b049e1efa0b6c465088905ae04b87f50bca07e20aec88301c610920acc8a502f5055e16f81ad0e2e0f9a0a9c1730e29052e16f81ad0a61052659880fb100609da0a3c829026213fa0a1cb310e8e09da09ec77b098e04d2005c1ff001504d638785f10e021ac2098c0230f6a16ba097c3df09ed019636a8064822f366c09a811705b102b608b80ac825b0c5c59741298ede0322090c101069d045e03686ea801b100419283a90a1a15dc006843b073504466cd86d309060572018ca310eb200c2073c51f0caa1b82032c06502f9037e6b88d73042a0ec2068cb3115b22bcc23f409f803209fa038c7c10d8d01b60d28518806f2cac46a81528013002411480368097012c3bb4037806e0024115813d006e04b43c18b2e80af0e2402b845880bf3b4419e85c480af01c423e4037801200dc1148b30806f00241158037045215c201bc09f006e015c595800904562c9410e82bf044a0b045c582bd044e2ca40368b2f01c2116402f84ed14020d542c085b907ae2a5c1ff861f0f2a1e2411e88df145a0ce44308363151a1c94557821e813f00dc0278b2a806f2cbc6ed809f165603840048225044e116402b835509da160401985b907fe141419885af043a36bc6cd858f0a32368c6dc877b1e7200dc77c8ebd164a280454b88df1e92337c06f409f806e2cac59288d514022a5c39a8ab1048e0acc15a811102f900de0048225044e08745c58057045600dc5978b2b01c211641fe862f0aea13b41aa85810b721e5401985050afa0d1c04f8441085e110c0c0860508d6020405884cb053e096403a82ba806f2cbc02b8b2b01c213b41fe879506aa0cf47688ebd1992095c6cd83c11cd2376c15181c905a61464208884d0b220cbc2948009044a089c22c862f0aea12dc07381471abe08746d78b29045208ac5928a97145a1cd41af832903ae337c0a580d1164e35343c687851ce61b8c2eb831904ee0ad420785c51e720c3456d8ad9006e169476282430292213c57d86311e9218f40da8ed9032e086c3e1879d0402092a070ca2d053902b6213820b02690236768825080cb1d6418d4057801208ac114821d16622ca457e8959006d014e598826b090100de5988a2d090100d640d88490252120c2844009806a2cc40048b2b145a0a72004cb25001200d45988b2b015a)) (q (ReplayFast.packedGroup 6 0x18ac2818582805700240068b2f08962c9c16f82151ae635c43ec80bf0012025c0068b2f08962c9c16f82151ae635c43ec802b04521784060806909121314033402b965e0214035800300a62034405812500d614f400481b7005504963378b2a810b027c004806b020a00342258b2705be00ac1c882151ae635c43ec80c1035a021431f86250d2102166b98d710fb2112c593800900d60414015800d05be0e440608b2f0cae01a40d681e1012e0854348862501be0744229833501a602144348082817f2cc40da82290bc218ac30c80bf098a2cac2f488df033e0aa205fc5e1012e019e2238451017e019c0f0410988962c9c16f8d731ae21f6406f82fb0c4a1882060c0e1165500ae0358b2900560e74516852e80572ca4035800300a6202c406853d020a112c5938d731ae200ac004809708962c9c16f800d04be01ac29e82151ae635c43ec806705422cac228815f0c7e18940668208805707841e386d90212112c5938d7105be0024006809704b6070c2f18b29119e097c42086991ae61f644668069052a0024006825f16522cbc228844f098a0cd406982d50056160404082e503120302084c66f16550416115821d020a014a035c405165e01ac4ac8b310c5606d2035c109080a00240068b2f08962c9c10a8d731ae21f6438c81cd12b230044ad8957036a06f430c8b2b013a01ac004800d045a2cbc46f83a5033e062c3dd834306d213142f4410992b22cc2082c0031651040e4ac8b3081ef2cc402988a315b60b1a078c5e108021142076c9f711aa27b2075c809000611ea071c4db09d5036614581ab165102760048b2b0812104c316859311be20ca040c09b01e603dc59d407b9662000c3f6402f8cca2cc403d8b27165e00240068225005e232c6ed8b31164e195c594880902e6089444580030026003c38581a90312134c17380170d9e063c03c847b146a01d44b282190b3616d438a81ab108222b401e80410ebe041c02181e8805f2cc46ed802f00f62c9c004822511962cc2017c46710aa00ba03cc079166101ee0048b3101c22a946ed818f0cca025c040840512ca0ad4196867d02de0184276807b02662ca4001880900de2cbc1aa83d907ee2054226408185c2376c598809701c206fc552818f0cca020440488571022212c594832d0d3a182c462872f165d02065978b3100a6000c59480e1001e004c38585810a9901fe59889651022120203cc003024901d62b3896500a501be037800d001101be516880911161e2406c806f012e0022037c7890006202440a809d0af6020403a806f0fda002427e8b2f00fe1604251855f0a0a01e42ea40d985ea0b8411e8b2480f3062c15a82030ff901d603c807504b102765168789013a237c595409d950622fa037c5c90b7617ca02bc8150101013602a88270a75000e00180e11655000e0018b2f15fa01341aa8be90c0a160402b84ed07ae0e841df809d0e160a9c41e81a480af2cbc026858100060d542768032807318441f582a4804f03340954003965e2bf41aa86050206009c001810500ad009e00680088007040c30280030aba1912001c00302062cac1c1838911e6062400482e1165e2bf40668a2d01c6009c04b888b009a16041aa8be90c0a13b43c183bf09de1ddc334870b0b7202c415381a500de0b943ed825b04c60a6c3b382910bce10c431e814f007203c407583a71012184a001c04d02060e0c1c48b2f0b0228b4071802715fa0d540048be90c0a000c04b82e10baa042427683bf09de03343bb870b0b720b4409581a500de049c17f861d0fb6096c1ec829101da0362084c38307121754004847d0c8a004c2ab855b0e3d041627684dc820728b414e8b2a81c7038c0708b2a81c7038c3028afd165e01341aa84e10b020e14019875c81c7181457e8b2f009a0d5407181030b020a9c1c283a10e15040e0708b2a81c71054231408b9402042203ec0cd04f50136026861680ef1fac290404d809a0d7c593404d965e002457e80770c0a2fa40264077965628b40048afd00fa04ec474808b00ee2cbc3028a97077e040c071809705c2258c453827d02b2243c2b540e381c625943b640e3812e23a40d682e102b213c408280e30ed904163358091020a041c0c0869d069a00543bb8115063105661b5864f020904ee0668008811701f40048ab1044a28b43e980cd11d216ac546407d8c5e2cac0048be9165e2bf403b808b0c0a0efc55888e90ab215242b081ad05c22a5c1af8155048e1e2c15a87290132040c2a9800107fe0d1c0ae807c8207010401d829502b102660068225090d021e2ea808681170334004407786be01da03fc5450a860aea03bc009001a05d40d682e10c0a01fc38a800902ea06b41708b2f01321dac03b85450a8607a426a803b01150266004822702ea06b41708b2f013206b400482e10a8a150c23084a502f2175204cc51303ce1c2c2ea808903a9022e1a985d480ff01fc03c80990a8a150c2524083827e131408740698c3a0bda02cc73f0fd6209414686830faa12f2026c3fd0972025c31780db05c20efc27285990ade0e341c58507037e0894111817105ae174418782ad0bea07d4593402f945a1a02015c30f11160b42013cb2f004e0be42c08b2b11be1f1a013c4ed0c0a2cbc1aa8009001a01640458027158a2b1c0268b2b00122c9c02088f305e2025c015806901d2) (ReplayFast.packedGroup 6 0xfb405e80c5018e03e422a836909da05e42018029094d06560a98b2f06aa19d20bfc2b10f062ca2044c3550c0605fc15384a90abe02240f54153809e2caa018c32914a200c209ec5bd027902164fb8084802b006c00a402785c2009a069c22502b2054a041c50301060cda032c77100c9021e069808680fb01f459241578bc2055a056c0ad022d06362fc8606831317843948b3082f317dc3308b3082d7000c1dd4167880a059a028c38900a103060608b30808b089c022400d801a00220b3c6a112ce11520b0c1591b36095c0e4415f882208ec1b0415385be054a08bcd5f078a045a0aec669093d0566006800880f701ec598406f80de2cc2075c0eb166101d603a8b3082af2054598400380062cc20aac1991661053e0aa8b3081c30384598407180e22cc20a1c7a7166104fe37f8b3082770b24598412b881a2cc2092c6a51661046e08d8b308243119c59840a7814e2cc2087c48b166104264608b30820b1e1c59840f98f9e2cc2027c04f166103d639e8b3081e70ae459840f186de2cc2077c219166103b610b8b3081cf09f459840df85da2cc206ecaf31661036e51c8b3081b3258c59840d792ca2cc206ac80b166102fe4068b308177204459840b7929a2cc204fca2d1661027656d8b30812728ec5984091901e2cc2041c083018102162a78a010185020e25f8b2e80fb04fc3f7407b9a9606746cd8d5f111a1c3c593887b038e04841448cca80e70c04598406d89ca18a2028c1b100a101ae1fe800909720e14317859880c716040c6403f966228b403d402b99be18ec0364015803200fc1fb86f88023002400a8b31002203845954015802200ac2258b2705be35cc6b887e90bc6233404e8015165627dc46f82db106622c454b8049146212ec031806b00562cac4fb8011152e237c45884bb033e01cc6b98d710fc61fa42f188cf05f22abc03e8b2f116202742fb84f90fca1f841ce87b309ce059c0cd407d801a1c62035c8430f1606bc0fe825301ba1a3c0488167048a07841fb80051275018e1d58b2f146228bc28788cd119e039c28f888312a225040de80ef108613c41aa85f70a5a0d0200ac02b0022027459589f7156223a43258859037628c43c581af122203b2008c02b002208a4598894d00cd0046015844b164e018c00880f5013a2cac4338014802300ac00886ed00c700ac449894d080a0904597401180222cc42258b270c56181405984e2802300ac570800316522cac015844b164e004447983850ca206dc00a401180062ca4008802b1656036c41a4011802208742258b27001a0b7c10a8d731ae21f64031821d001a112c59382df042a35cc6b887d90c4a01f2031c157060e01f2008c02b165627dc0018b2908962c9c0d68011165e01ac34840119ae635c40158b2b00062ca410e800d0c0a112c59382df042a1f642f188cd119e020c30e862507220a5406f80e3075e10ac214801100c605dc1a483e9145a1ec41b6408380062ca42258b27035a1a4203ec3910c7d01ae015862f028618742c0894d165208742258b27035a003416f8d731ae2025c1c888b1021201ac01083e906960f1c1ed86cb01a901ae04f81e080cf08a40828b308057112c59382df119a233c5978009012e0a5403380f1166201ac0d68b2b005610141fe840307fe041451688df00fa034c3bc803b01ae043c34b871f05aa158408c86c080fb2cc432b88cb067d00ae015800900d6112c5938069012e233c466829500ce2cbc22884530bca01f40f080bd119e233414a863d0bfa0c4406f407d8012019c5958097119e233414a84530d4203c4598873108962c9c01087dd00fa0124041407d8012019c2258b2705be01f2041ca2d152e05843d2406b9656002404b88cf119a0a5403380f101c22cc2033cb2b017600240068b2f00ce10140358b2f0056112c5938009119e233414a82151ae635c43ec85e301060784002834d01b202dc312863f01e60792035c085097e2cc4595844b164e131426788cf119a0a5404b82df042a35cc6b887d90c7e05ac2f285ef0d420abc12c8a970d49019e59784bf1662112c59381ad00120b7c10a8d731ae21f6408280bf00d6024c03382a1165218fc00186250fbe014a05fcb2f005612fc598810508962c9c0d688cf119a0a54004800d012e0b7c10a8d731ae21f640f0834d00d602fc6b98d7108962c9c59781e1069a12fc598810500122cac0d684b90a9e131426782df042a1f6446780671652000c02987df0a2e18942a882d50ab202041e740bf905e1794211863f0c4a17f416b80f908d902ee060829d166208a410740b7897e2cc40d684c5099e021431f828302d617940798b29016e0cd404c80030162034c3ef84ca810b15fc2fe84ee8107131426782a10c7e047c2fe84ee80d7153c59588df01b9019e00484c5099e00341c882fb0506189416b402b965601ac0158085017e112c59381ad00ce04140048097001a0b7c6b98d710fc61fa451680d1024a28b42258b27001201a40d68067020a025c00682df1ae635c43f187e9119e0e44084819501ee1b2434885590aa2033404181cd0b2a1c543db8605058e02ec4ff82650a2e0b52092cb29000614f429787390b2a127c56d880d101607340668273065a056205fc08501c22caa033c009001a2cbc2258b271ae208b438c8267039e070c03380c0810b00ac2008b3080cf))) (q (q (ReplayFast.packedGroup 6 0x220c66580071bb6056431d8cdf015a3af40428e68803f0024276863b19be1eb41e28d4b1abe068415b805c802b12d4595400d96562ac40784007800e013c5954007965e007c03784ed06aa001c00a8009001a000c02980e105c2030405e840511161bdc37e86a900ea01943ac80a5164d007e00f80290b022cac0068b2901ce1e0c029860309da266c1aa80d5006203a4354818f011e04b42dc8505009500c60048b29001a039c0298783132e2cac014842d08ad007e00684ed003e000c0708053080a1e5200fc009165204e4143400d9656003437e8014801b01cc06a80b101a202440638b2f065a02e459480290f06003405389f701be263c03589ec801b00240588091065a034402780b916522cbc3c18e7f00e6035400080c7001a357c28d809d1b3607fc2e1835b1b6200c45938d4b039609bc2de88970492112c31d8cdf00f6148c1158f3900523af41e6803f09da007c00487830b020d5c4538001164e2a941c280cf01520f5c1cf8507030a1a2c251818d018a0e74142809306ca1f94075401f9df2133436f8ccb0796058c0d386ef1336007c4c980df102e0b3c1ce80a30666024c40d805a8063002459580b9165202c4048832d005201ac5978657006203cc0598b2f0b0202e4594822b015e13b432f835501061de42378505070611dc0254031965e02e43c18b28805f00d4076401f805e0efc2dc400d801a061c597400d8172000c0298029018202f4018800d003e1bf4032403180522c9c00a80e90dee038405c800300a6035c0c786fb01821bf40268b2f01ea03440ed803081eb0024178874500de21f42768238810700240bd87790c1d0036041800c802b020c00a407b810601ea00fc083003d0136041804c81e7020c0aa404f8106013a037c08300dd01d60418074805f020c01740578106015c59840038106000a078c083029d01c6041807080a7020c02940ef8106083202dc08300b503b6041830281d7020c09240e78106046a070c0830cc5037e041889481bb020c07940db810603c206cc0830a39035e04180ee81ab020c07340cb8106032a068c0831171031e04188b68187020c06f4073810601ca060c08301b102fe0418102817b020c06b40bb8106035205cc083056102de04180be8163020c05d40ad810602da04fc083013d029e04187028143020c24240918106024204ec0830e3500ee01d8008813312c4592409382462c9c5528771026e05240c181770499020e5978083005101de049814500ed024e6658cdf1abe0d7408886928033366c2de8019026a37146e388cf0bc62102044c7a91b361c3c0a6805e8067352c1ee8b27049e00cc219877b0896207a019cd9b006502166cd8129015a18040a381628097129c26a804b07b501fe6d78b291abe119442986bf022501e6371852a80ef357c1ae807709fd0136001807502d500fe75e833d0a5500ce6a58b2707ba093c09e4029805208a4595820f0539007e06d8093003d00a60708b2a803f1aa400a401990f600443df4015801a0384595400d801a0024216400d965e00345938015027e2ca43c18015021e00345938a99013e002409f8b29043a21ac3bf81030986034400c8091017603b4388875513ca1c741d14019964e056404b809f0efe0b84356818901ee096c3eb8396802b007c11580910176005408180ed143a1c4432e854f02060594592800d164e05643bf8997013e2a6406882e901960e7404b82e10031005600a8b290f062cba00fc015165200a40068b2702061ab43bf801f01ba027c451809d1656237c2a3845680531e0c597401f8206014a00ac2b10006030400a80b7075a04ac4b780ea802b00345938b25012e000c158815700de1dfc00382e1013e2a6401f80f10d4601e403f8711116e030c2c6854f002a2cac52a816f0cfa1ebc11a4019964e096c1fd81770092124c24d81690ead00561f28142801b2cac0068789024100360068b2b11be00a459580f5001a002400c801f052a101446f819102a60bc400a80a70c062cba00acb2900060ac44458157000e02645978667089e16041aa84f10d4204ec05880a102b611641ed8a97002900a634b80290b162c92014c03f165100561bb856a801b00545958033001a00540048b2f0206237c34e87530166115c27881890cae1cac0ba80288067198c594400d802a040c0068091017603b438884f10cba153c1588b2904562cbc004865705e202cc1ca8b2b0053025c205831f03020d2c0578779114100560048b2b002a0124020802905622ca43c18b2e8053002459780290f062ca200acb2b01ea00240a980150a96150c04f8b2f06aa00cc59782b10f062ca2019c2e700662cbc3c140339652000c03780790e72001c1ce8097010a0bf4278837900660a540c080bd089d005600a82b116521e0c59740159656005407a8b2f0012054c2c087831652000c03781ad077e055c2b9809f0d46116405c804d030100a6001806f052a06040ab803f0d4604143578498802b237c0048a9f165e0bc400a8b2f0b0205d403780891651005600a854f02fe054c2c0800905e21e0c5948003021204fc0ab8797000e0efc04c843f0f3611642cb40158012025c1788b2f002a15842b18383071205fc3c480070baa226c1b9401582a62cbc2c0835501ea025c1788029153e237c019801509e20f542e0846880530a540c0809f032a) (ReplayFast.packedGroup 6 0x2c594800300ce014c0a580bb016e030c593832d0cfa2a9424786a10afa2cba006c009019a0efc006800f0052001c1708097000a09c4595808b0cd221cc0128181165e16e406e87948023002400380cd05c208ac2b182cc801f0024014856f00d900360048029000e005c1128026800b002401480cd000e376c0118005003a39a459581591d7a002c6cd82e100ce0b440b08309001e3be400986ef001a00241848d5f1652002c0018053017602dc196800702c2376c7348159012e366c0088daf04ae01fc089884d0b7a00bc0168b271a9a093c00c86e300be069c038802b025d003673f8349001a21b43d4884d0822337c379400d801213b473f80cd000e0b84005806705a20c246af8b290006014c05d80b7065a0c346ed8159012e366c6d7805f034e146441485bd0c0200643bd800d00d200e41ec8119011602644f6865d1106264c06a4013801200a406680070016019c0b082e105a20c245958b290006014c05d80b7065a003c0108ef905d6007c595801300520024005806702b2001c0a58b2900060efc2b0855901960d141ce88a8805f002418480071bb618ec0ac8d9b1b5e1dec371805f034e01c40978ccb09fe337c06440218012001c6ed8e6902b2366c18582a31abe0cf401180050042007459580971d7a00446d78b29005e095c03f8113109a16f42c8807900321dec127802d1a9900be0ac8d9b06160a8c73f85270a5621b428c816c802700240058067001e3be401480cd000e0b8416883091abe2ca40018053017602dc1968ddb003a39a40ac80971d7a18ec6cd80111b5e2c9c6a58013005a00bc0c980a300e2332c66f82008027002401480cd000e0b84005806705a2004c16680270ac6157c1a2400f801200a40668007012e12e431783fd09ca003c07284ac805f36bc0ac8d9b164e352c0e5826f0b7a1dec734812f02fa13fa016c009019a0b84594873f0fd6209402c828d0d0605040458014803f008400e8f391092117c00f4013801200a430e800b00ce0b840ac8b2900062cbc1a585810ac2156404f83d70ee603141f483eb0102129a007c0090026005c112815c801b001c6ed8daf00662ca2005c03f02b2366c6af81ff000e376c005884d008a1042005c00b007e00346a68d5f19be2232005c009006202fc01a84ed1cfe3ce4056803700be3be43778ed11d7a0cf40038ddb02b2366c01f8d5f001607bc202800d1cd216443cf8255165603340088d4d0396044c01480bd018236bc59487bf0032003c3008383005e00b40318b2e806b2cac05e80c1003500b601d8e7f0037027c0de8ab10f55003e0048e7f0c0200bc00d8029164e01a40d68159012e001c170802d001e089434c817301a60f8c35b8f390bca026c312803b008200f40f4856906f6010c10980470c7e038c259402d9cfe00a459381ad000e00d479c803b00a22cbc2c0802d0e41006e00d8f39007500be75e80071bb60074011882903263ce4017402d80122c9c0d682e10ac215240f1802d0cb100ee75e80071bb616bc27f812f032600ba01ac009007601040438180801b0024066803f015a02fc01b805f000e376c0ac8d9b1abe002c0f7833d1d7a3b4473485910f3e00240188ef90dde09547348b2b0c76030401f80bd0b7e357c05680bf00523af40038ddb080a05646cd80111b5e2ca479c80db154a2cbc063832d19be003411580351996032408b804b0ce2013400482e1077e062c3858159012e05d421e826302f60d4c2c08374809b13fc6a5812f0402064c046845f01dd012e00481590062001c6ed8b29007e2cac66f863b080a02fc06080ad005202f42df80db154a031c19680351996045c170800d04560b4418682ff1e7239a46af80971d7a3be4025800904e2047408a8473069a11aa025c10d051e012c00480ad005201a400382e105a20c3417f8b2b0cfa2a940ac8097017e10140ec804103a6077412d82950bca01340048097098a01f40b383bc809b2cec08f804d00120ef407f8166809b01342a7842107ea1284299818109da1e52026c009012e1df4085811d0169012e26284cf07920ecc097819308be007a01ac18b16560efc4418677140218dc37c88af00c21e5401a4037815a3af473486e3165600fc6af8159000e376c6cd8daf165201142de80190ef61cfc3f5813110da1ea473f824f051a353401b8098808b00fc66f86f2807f2cac0228029007e15842c78b2e805f117c7a480ef0bda00bc046404591aa027c05e80c1152e1db201fc009000e06e40144031801210b4014402b8012366c665863b19be032403b401f815603b2006c0090052003404b818b09da101402280cd006203ec07e8b2b1cd20cb42da801f199619e42ce8a0100c200540998035165d007e004800702b2366c66f85d903923ce4066863b015a00a405f842d1df239fc04b833d1d7a3b4459480031b5e0b840088ddb0056007c20885bd02be08bc04480850f3e1bbc121819308be3d2407785ed011a03b47ac85fb0832015c30d403589da1c2c2c08355104e0aac1e984590cd217540b883f6806300240568007005202fc006842d1df239fc0ac833d1d7a3b4408080fd1652000c6d78d9b0022376c074888302a2272c66f8ccb0bb200ac79c81c90822057c426879f0dbe007c09a83cd00be1bbc018819308be027c0d980a11e92292c2f68f5b01d900c6004810101fa)) (q (ReplayFast.packedGroup 3 0x25c00180670af5000e0058b2900060e740654001800203645944001805200042b08009005203340068001000a0b8404b82711656022c005862f165202ec05b832d13ca004400a848f114e006c0048029019a001c000800d04560014170809704e22cac045800b0c5e2ca405d80b7065a279400886250c3a0b4417f8013001e01540938b2f0302065c04a83f0802b2a5c5954013865a0052008c00900921c24083400f8052209c597400d80162ca4001805280030024014800700020ffc013822b1652000c35140018052002c594800300020044029400189da003400480cd00520b8404b800504e22cac0458001000e) (ReplayFast.packedGroup 0 0x48001000e06dc014400180120004005815905c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008600800000000008000400000000000001000a090000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008600800000000008000400000000000001000a090000820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008600800000000008000400000000000001000a090000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 76, 79, 85, 87, 100, 158, 175, 219, 229, 230, 235, 250] 0x40008600800000000008000400000000000001000a090000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
