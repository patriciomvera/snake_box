import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10f18d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1cc32855) (leaf 0x12781e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x114197) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722d44c839) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c678cb)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1181ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x20230440841)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f861) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11018f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xee1d439833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x13623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x106151) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xbf57723a)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1822844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x10e1f5)) (.fork (leaf 0x1da2b45282d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a23346288d)) (.fork (leaf 0x10c16f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1171a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1111d3)) (.fork (leaf 0x15224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xba56d236)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c64859)) (.fork (leaf 0x1a224447889) (leaf 0x131832))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xde19c17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234467891)) (.fork (leaf 0x102a03) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x1422744d88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63d479873)) (.fork (leaf 0x1131a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b899) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc357f23c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10e1e9)) (.fork (leaf 0x14227c4e891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x17e2dc578a7)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a23346588d)) (.fork (leaf 0x10416f) (leaf 0x124898))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c53867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb8569236)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x11718f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x112a23)) (.fork (leaf 0x17e2c45788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758e3)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x19a2444688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x79072)) (.fork (leaf 0x1e22c456831) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xc157b2f4)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c48821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x104177) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021c437831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x133836))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x1622bc48831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xb4561234)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45a839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12620c09803)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xc4d82302)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1181c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c698c7)) (.fork (leaf 0x13e2444788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1da394568a5)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d633c6588b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822c4578ad) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x139842))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11b806)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227448821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x11318f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a472865)) (.fork (leaf 0x17627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xf61cc31833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10e195) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10c15f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x13a2444688b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10c151) (leaf 0x6a054)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xc05792f0)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1822844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1ba354668c5)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c437869) (leaf 0x12581a))) (.fork (.fork (leaf 0x109147) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba35469855)) (.fork (leaf 0x15226444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x87)) (.fork (leaf 0x1822c457831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c4b81f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xbc5712e0)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23646b859)) (.fork (leaf 0x16224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x116a2b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4781f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc3d802fe)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c63897)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1722644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0x108a0f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10e1a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e635c69853)) (.fork (leaf 0x18628c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4d897) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb956b236)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1101a1) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b859)) (.fork (leaf 0x14224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x1f61ec3985b) (leaf 0x129822))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12689c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d1a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2744688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x10e1b1) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11e88c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ca38c62865)) (.fork (leaf 0x1762744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3446684d)) (.fork (leaf 0xf61dc3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea35469855)) (.fork (leaf 0x13623445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x102151) (leaf 0x5702e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11d80a)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc59897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c71867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c728e3)) (.fork (leaf 0x10d197) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459833) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x11f88e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10f1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b897)) (.fork (leaf 0x11218d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17a2d4568a5)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xda19426845)) (.fork (leaf 0x17e2dc53897) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x12622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x110a1f)) (.fork (leaf 0x1622bc568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11218f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1762744d81b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3346288d)) (.fork (leaf 0xea1cc29833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x109151) (leaf 0x5d03a)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xbfd782ee)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2782f02003d0740d01601c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e27c4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x420740c815)) (.fork (leaf 0x1722d452895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d639c71863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c43786d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be2844f897) (leaf 0x13a844))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xbbd702de)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16629c51883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0x14224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc53897) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234467851)) (.fork (leaf 0x104a07) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be344678cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1161a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xc357f2fc)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1101e9)) (.fork (leaf 0x1822844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee35c698c7)) (.fork (leaf 0x15e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2cc52895) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1de39c578a7)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ba3346584d)) (.fork (leaf 0x10716f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc56831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb8d6a236)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b899)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xda19416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c64851)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2c45782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822e45b899) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3746a855)) (.fork (leaf 0x15a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2102202402803004)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11e80c)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b42682d) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19e2bc4780f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x106a0b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea39471865)) (.fork (leaf 0x13e2744d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1de39c678c7)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c62855)) (.fork (leaf 0x11e23445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x5602c)) (.fork (leaf 0x1e22c457831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4781f) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xbdd742e6)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10e1ed)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b23544c859)) (.fork (leaf 0x1a228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11f80e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14227c4e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x15e2444788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d4598a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3945a8a5)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1d633c6584b)) (.fork (leaf 0x10116f) (leaf 0x124818))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2dc53837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635c69893)) (.fork (leaf 0x18622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1622bc56891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x122814))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844e821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x11518f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1422741081d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1111f7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239462865)) (.fork (leaf 0x17627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a3144684d)) (.fork (leaf 0xf61cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x6b056)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d81f) (leaf 0x128649276))) (.fork (.fork (leaf 0x105169) (leaf 0xc0d7a2f2)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b43284d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844f891) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ea3946a8c5)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c437851) (leaf 0x12589a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea354698c5)) (.fork (leaf 0x19226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x4e01c)) (.fork (leaf 0x1e22c457891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e2844f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xbcd722e2)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11a804)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11620c05803)) (.fork (leaf 0x1762d4598a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xc4581300)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4e821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x15a2944682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da344668c5)) (.fork (leaf 0x10a16f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1111a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e29c4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x13224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be2844f89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb9d6c236)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x1422744d895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb1d5c2b6)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1111a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722dc54839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc2d7e23c)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744c821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43a869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0xee1d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x10e1dd)) (.fork (leaf 0x16a2744a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10115f) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104151) (leaf 0x5a034)) (.fork (leaf 0x1622b454831) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11d88a)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1121ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2cc53837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c728e3)) (.fork (leaf 0x111197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c69897)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc658523e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cc2177c0c305dd0d1e77f8f0113fe28040b840fb95b2087c07d433781f62b62197c1710ff623e207acad9163203d218dc32516a20c8204fc09f15b10c6672c8e6e862f3b1c0c08ec8861b3d3c18643138eb62b82187c37108d90c0e1818f58861b0c0c7ab430b93d627a457a4121890211d2068c12101a10c2637b863485ff2a7c17f43079dfe0f5c780430591322dbc44b43039ea606447aa430196aa0ca217fc6650ea10bee5c9879485f3031c07e817085e3227c4508af481a303440ae42ef827e05c2176c891173e223a04fc09f15c215e457342eb88de2ba2173cad7128e16842e042e384ce09840ad42df874a0eb402883d302bd0b7633086b685af24645ce89168597073c57042c18eea0aea15ec995132e057215dc8a3113a05c215cc847149a223a15bc5c515ad0abe1bd82a7891e11aa152c49115462b82147c921051d0a8e19e8323052b0bcc17a815a852704c447a828f924a05c2146c5c915ad0a26570848f013a07ba142c0ff0202057a141ca8d150211ca140c8bd11820572098c8f1026223d213dc2c9059e057a12fcf711f01068e0d18dd084bb068c6e7425b8346373212cc1a31b95095e0d18dc8832b06546724253832a338a126c19519c109260ca8cde8487065466e419b8336335a11fc19b19a908ee0cd8cd28473066c66842338336333a0cec19d197108c60ce8cb6845f067465a422d833a32ca115c19d1961089e0058ca8844b074c628422183a6313a10ec1d3189908660e98c4a842b06ac61741bd837a307a109c1bd183906fe0df8c1083af06fc60741a59802075c0d28bf28417075c5f7420995a22002101cad10c95080656a857a83fb2b442b141f995a213f20facad304a5079640b89da83c30cd419141c18d7e2dbc35e41af886606b632d86bc835303d456c41a39b8a00046e3402b853200ac150419d995a05ec657419b99963334333419599b205fc66d40e98b462b8a046cc99192e31ac5938c6c8017002c6498c828017078404681d318a6074462281c1186a06f461280e9033606740d181a9032a002c7bf8f7d1769002e0058bc2832b06545e841a9835a2f6a0d1c1a917d106760d18bf88337066c60440e9835e305a046c1d303a206ac0de81bf18ce31a462a8c5718a231046218c371862307c60880e9034a06745f88bf317da2f840468bde81d330045fd80e915b107860e981d1035631f463f8c6b18da077c6318c51188630bc6138b171851077e6368c6b18aa2c8462b41d783ae2f740b98bde83af06745f041d3988e05f462441d18356070461941ab83a2074c0d581a5033a300c6028bfd17e22fcc5f68be101122f7a0e9c1bf182507460de8c20838307040df81af182907060de8c22837f302c0018c0c837b30640bc8c1a835f066c0d58c068337068c0cd8bf6834706a40d18be6835306b40d48bd8835b06b40d78f7d1ef62eca0d7c00b178106b60ca8bce8357066c0d28bf48337068c0cd8be4834706a40d18bd6835306a40d58f7b1ef22ec20d5c00b177d06a60ca8bcc834b066c0ce8be28337068c0cd8bd48347068c0d28f791eee2eba0d2c00b1779068e0ca8bca833b066c5e9819d03463dd47b98baa8347002c5dc419d832a2f1a0cdc19b033a3ddc7ba8bac833b002c5dd419b979206565698bc480172b3c5db400980122d8c005419380122d84005419180122d7c005418f80122d74005418180122d5c005400780122d040054005800a2c14003417f800a2c0c003417d800a2c040034003800a2bfc003400180022bf4001417b80022bec001417980022be4001417380022bdc001417195aa2b44578415f95a62b3c577415d95a22b54576415b959e2b4c57541599592002a0abca6900150556533800a82a7298c005414994c2002a0a1c979001504fe4168006827b20ac003413b9052001a09ac827000d04c641280068257208c00341299042001a093c81f000d049640e80068247206c00341218fde000a08fc7e7000504763f2800282371f8400541198d0e001a08bc685000d04563418006821b1a0400340fd8cfe001a077c67b000d03b633c800681d719dc00340e58cea001a070c633000503463188002819b18bc00140c98b22001a063c58f000d03162c680068187162400340c18b0e001a05fc547000502ae2a18002815314f400340a78a76001a052c539000d028e29b8006814314d400340998a66001a04bc531000d02562978006812714b400340918a56001a047c4df0005023626e80028113136c0014087800e13640024085800e135c0024081800e1354002407f800e134c002407d800e1344002407b800e133c00240798006133400040778006132c00040758006132400040738006131c000407180061314000406f8006130c000406d89760022035c49f001101a624e800880cf115c004406588aa0022031c3670011018612b800480ab08ac004405382ba0012028c1590009013e09480008097049c0004049824a0002023c11f000100f608e8000807702a4002402f81420012016c071000900ae0358004805300bc0004027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3574266cd47099734d4264cd1f0887342c121c22b19ed08ce64e820a845710e42218243046632fc64d822a8887339c6744439990a10d662c8c6e83af2fb40eb425f97d6075a112c25f044a10d47b34225844a3dba12fc25f087210d47b24439844a3db21a4c3491e5a10e4791434986923cda219c4331e5610e4790443386923cd2211c42306b23b12211c3171da1097612e83591d85097618b8ece84b7096c1ac8ebe84b70c5c765425984b2096c2178dee84b710f46fe42598876382a126c24d04b210bc6f64259887a37ea126c43b1c110926124824d085e37aa126c43d1bf1092621d8e06847708ec124842f1bd1092621e8df6847710ec70241a3834608ec2258db4847711046e1423984ba08e42258db2847311046e0422d84b608b42258db0845b11046df421984b208642258dae843311046de4213842609340df8cc30475084e6738cec8417082c1248239045a3302105cce719d5075e10c84230866084c0eb820b0885131e758833f1d5d13164b78ae6825b05ec0b6814b025911ce0bc854f0a910fee397872b13b50e5e0bd836f026604b21cac33d07f50db64f489eb072e0e5211ac001047a0db411a446b92ca25bc1d0832880b7015c02d8a550d6d0e2656b859d07110b2e54b8ae915422a7c165846a855f0abc574446f95ae170c5b9828c82c32b7c3938b750e49051e0bf83d5028e06cc09b816081f32ba42398b5508dd03d607a80f885f70bec57144c388e62ba2260c46b15d111d623a8ae8897f1d6457044bd8eaa2b8225dc72315bd12e63908ade896f1c9c56f44b58eae2b82259c75315c112c600387e2894f00043f8418f831e29b20c8c1911561128e002882e8327064c25a40dd81ba2b5a24fc5c115ad12762df8ad68933170c56b449782fa164a24ac91315cd124648d8ae68403027c100448b800208d20c0c18112f5121e0bd812c810705e404140d981b22b5a06fc0df15ad12160b98030831b063456d4187830e2b6a0c1c18315b506260c48ada8317062c56d448382f618d20f9c1f315c107c60f88ae083ef07dc570447f922e2b9a23dc91115cd11de53d8ae888e31c7c56f40f381e62b62078c0f115b111b62368ae885af0b5c573422f82f2152210ec79515c5002600484be837f08bc10e8ca11946326464b808d08e20874650808d1946320c6438c71037e31540748c5688e32b5c0838c81190e31c40df8c55016e315a10ec21d190506160c28ada88d302ec05c815a88cf2b5c3cf855d056d0dd61ba815a81ef03dc56c446582e620dc28a84e28887110c5ff421d843a322a1b3c3671e9111861b38f46886710cc6154423884630ea22fcadf0ab6117656f87630e45116e7928a511e4d116671a82d11c6d115e6b787671ae1115656f8ae10ec21c9c072875888a73a244938e8a88a31b640e48171089b00140af444b9b5606ac6d444499afa35fc6b78d711ac62cfc6ad44479c6a229471b44458ea22b82153c321163e0caa06bcad701b22c7406b422785422c2414e4221864e2d2419042159246247c57a41df917e230c0e9c2a715d10746218816707fd06ae57187c4833b199435b419b86e210141d2419582e6138a071cadf0e4e2e1c39140bd8c7e1c7a005c445088e06540cd81bd199206741108215001606ac0e881d3195232ac0ef80e318ae315464c8c97184e30a405e85af15ad038e6178c43044e315464b8c3701c62b62113cc51187e313c6328c791906323a10ac21518be089c0468c748443089c046822118f232440058caa888f339c67844459a0633d2118cce719dd06f61188445043a32440de822118f51116653821d1916320a10ec1bd18ee31d40ef81bf834a316a0dec1a5042a31820d2c21d088a111c0de81bf08860692223c433185911162118c3c88872fec28d8bfc888336dc0038db8887b37c40028df2887737fc1378e0086b32b6475d83591d7910e678d84171e390d9e1b38f4509063d0a1b3c36715d110d67b081931ec508967b480091ed5088610a8c65044a108c0e88c40842b088421a8433042910d62118c3e8867309c56f8c290ac110be5738de310323792212cae10cca1eec3ac4423986e027c61c441b992e326420cc6250c3e05c2208c171081f05f40af440d929e252457a44098ec61d8415d4401800209a420043ef914e0fba200c23d04690ff63928ade87f72b5c19f8559056d0f6677f83d91e010fbe456817087db0cf41ef41ef8cce027c3a781ee87d320d45168a2285bb0b740ae43df9082211c19140a98d7203ac054817087a70f2c3bb82f087a31c7456f43cf83962bca075c6b701d61ae21e5c77b0efe0aea1e4c2d905a6057a1e2c47115d10f0e4c2898702b9036e3cf87a315ae2b6c02080da8783010456d43bf829e07ba1dcc83f108a05721d0c0af15b10e7e1e983d502bd0e161c3838502b50e6e47a8b9711ed0e6613d829a85df2b9c48d82ef12210e5e310862315e90e564f789eb13d227b40b8861b0c3a2bd21c9ceff13e23c021c8c3d5026e0ea21c6c3d5026e0eaa1c5c17f07aa04dc0e281608713154c2e043679e863d14541436593e627e457a4361922a2b9a1afc991131e05721aecd211a6d03e607c8ad882430dac090435592362de448c411f95ce204408f8918818b2b5c06380c50b7d0d461ef8af2869b277c5cd89e2869719844ed41af886206ba1a4cf2f031e)) (q (ReplayFast.packedGroup 6 0x97c2c884ca8823097c0eb841084af075c12f859104ae394221cc1d704be10e22fdc1d704be10d46c445f984be075c121423384be075c119408d84be075c04642e384be075c1718d6489b7002c26d44d98016136226ac45b09a90d2622d83488867116c219442388b6108a280c5e10a0113fe2f084fe84bb131c12e4359898e3ab41ac45f78bc23b622fac5e11db512a62ce859f02b9124e249842706ae088c25480088be71fd447845f18892350c6a645ef944a28ac57a40df8f021df40b840dd81be2c1c06e45979026165a2f6c8f3172a23d22bfca7d0afd17ae71a82d91c6d15862b08ade8bd309a4136815a8bcf15b41b045e594aa16042a644b395ce05c440382ee888b12cc5c784448bbb12b45748ab915c5094e41a8a22842713144b2831a8017097c12982131a0e178c2ee800a8427084c00545e3837633ca2f0ced313263b5212fccbb197a04e456d41d795b6097c02281d68bbf255c56b45dd837e06f22edc42907fd176664c8107192d04a609489e28baf04ec09284948bab162c57045478a8e2b822e9c0590069174654c8aa308e900d601a84848b9f091c2ae88f08b9b2dcc47c45c9827604ac47945c787fa2dc429245c588560ffa292cadf0ec214921fecadf0ec219141fe45c3902e279a0aaca4302aa279207ec47101fa12ea2e0c24f091516fe01c84848b77029c051849c825304a44ed457f92fe11da061c47b0afe124406181708b6f3be4286856304173c1c78483071dde3bca0d2c7f3094d02360d2808d0415010e12f804303ad16c670a8e288377346c0dd8d1c8b5b228c2a545ab8cb6278c08b86bc8b533b8c7794589846208920cec19d0cca16222d3cd1b0db234722d2cd451a99045657086590d7a0454189459b95c2196425f81150d79166606081708b2f1fd4253427384f209cc0ad459591262e6444a45939a361b4468e45919ba6091c6ea458f8922030c23d458d9ade1df46b8458b8cca293c0ce8589812a1af22c2c75f0b09063657087610319161e241815c8b0b1d9457a45839d023a5a2c0c07f00f6025c054412186a62b6202ec05d02410946128848a8aff2b9c4058491027622622bdc06515e515e615d81710aef202c44c457595ce2de42b685448ae30ce4191456f949e06722b5cef71e0d15a61a982a68acb205c52688988ac71354211830308c208c418682248abf1d8c0b84551864e2d2c191454f9a9a358a2a5c54b173215362878a551129152e2878a55112515262aa822e8a8f1d8c2b684b48a8b2b9c1478171101612422a1c551045d150657086590ec212fa197c293051e156c197453f851e05c43fd88f68a7b101c0e8453b8ffe2a2c478441f883e0ffa29cc171051e156c47b4537916622bc57a40b3816602d40ad438f871e0e7423a45358816010414c4533832a0572298c1cf039a14620c6c65d097d061e56d818716560632297c4ed032914b60b4815a8a570534243452982c6121a293c29b16860a7a292c645097103262ad84bb019223d21bac9ed13de05c21b9c37306e9048601a80b502ca1212023c12115d100f6023803d0981148e2608521839e07340ad451f847a056c0998379039a0e060a58486836f0e0c1c0815a8307060c59a8184836706cc0db815e8a3b091420a8298806f00dc0b784848a3309f413f815a8a2f204425345139dc23bd2288cee11de1096e76b8eb304b5134e7478ea089a3398c73f44cf9cc639e2266ce3b1ca1132e10c8e248993384471244419c2238aa21dc4410875126e6ba8d8888a335d46c7444b9a92357a221cd491ac9090e1218d36845708ac689443d99f2344a21cc22b1a1910be67c8d0c84af08ec2258e3c8477086421e8e26843310bc10c823b04ae376a217c42f1c25086621c821909a6368221cc43509a2362a21ac411099e35da208c2e3099a3582171c2e30996352a171c243099234e2121c2330886348a119c22b0486343a115c233045633ea018c00f001a05cc02c82e300610b6616c88ab116a0b4c20843e78da207142284309930605ec330863f06110d9e3ea865086c72aa432742299582159210bc229042d09561b18254847f126c1f341a5834a08fa105c1a5190e082c21c8c9e84670694119843519110d261a4836689ab13541b3450d9dfa3c32285cefb1e19141e77e8f0a8a0b3bec78545019dba3bb227fcedd1dd513f6755835889f33a1474e44f79d0e3a6a27ace851d3513c672c8e7089df38c472344eb9c66391a274ce331c91139e12c8e1c834736540d144e39b2e068a270cd6d1b01137e6b58d8089bb35b46c144db9a7e355226ccd411aad002e0058d2e84a7002c696423f990e08ca0d2c23f034a317211fcc5918e508967ad822484633d6c7af41bd837a345a109c1bd1a29002e0de800b1a3106fe1098cfc837b13641188253047e06fc0de8cc689b3084c68044d7842633fa112cf5d04490c0e7a8830286cf3cfc1b344619e7611821a4cf190691135678b834888673c5421944239e2610ca1acceb90845097675b825c862f3ad418b83591d810c5e18b8ecc8897388c21ec42f1c1d09666f08258849b377c12642499bba092221dcdd9047510be12b843b087a375c2178de6887b10f46fa443b8876380a0d1cda7034508e66d28238845b368c11644419b3e086212bc4d304ae11046ce844b1b5911062208dba89a7361c268cd73099f) (q (ReplayFast.packedGroup 6 0x293c09444b395ce021403f8087117a097c2598ad7098a0a9a392c26f0d0e03840ae8281094d1b0e57486c309811c8e19e86e68e431c74055813f0d561b4c0428ae7101e22fc10088f304be15f411481fd0df62b8a38ec71d15c61bec56f471d8bba2b9c4078ae90e1e0cd424082e9024a154c236837906ee1c742348ad88e3b08841918551098a09bc182471988d22b621ccc03f073102ae09f80aa8e2f181477b470f957a2b8a296c16b0a5902ae573880f01551c3624d821884030d843a082008e0f0914383470b808a2b6a383c48107591c16022849e8e03145444a46ff901a2252092c125027a17f237ec6df15b6041430a86268deb35bc1028d708ddb081c6a18d711a9a182a375cae9098211b4244848d08fa2bcc270834f065504fe093813f0bf91ba61a980af06491b9e1a980af06511b9636f8ad91906176411946e387721652100c20106c11b8617b83208d5b1ab436fcc55016e315a36ecd4f1ac619e2369c123026a17f22a9c55315c51b2e3098e2c8d932544363c55d11dd0c3e2408371061e2cf423a40bf867202bc19340ab817e02ac1b046c5907220ec0ae46c396b20f1235fc6f70df2057235bc8ef174623ca356c08d19051aae5708665149e04a2354ca4f12fa288a353c2d906091a8e4f08b9d13c51a860b6816f052905a60b581690529138619884e08d3f38d41e48e368d3b08b46bc8d8c8d3738d427e8e368d330114146445d8cca279a15ac51b056a223a20fc45d083d1a5e09983a48d2b146c02c88948d27053c1cb422d8b2208b210cc591043108e62c8823889c7164427141a38b22068a11dc5910475132e2c884ca84af164412b469189020dac1d6468f897611c424e809305f11a3677782591dee090c2868ee309ae3b7c1c98f068d170ba419a83de8d1302ec02b84848d0f2b9c15281e4879b05441e6447795d22a0445f84768d0b261c31845a59afa0f6422b85a48d070a9424789dc8d03037c56f467f95ce2a7c2b9847a8b37196c36686bc822b2b8408a8b790b3519f6573880b12420d5233dce35116a38da33ccd7b1a86112a33bc8430a2a223a33ac9db174a2772339c50f116a2242338c3b71ddd19be1d281388cdb01fc042853e83372b9c14785010ada0b5a028c19b080a01441d6466b95ce0a4c2ac85008c0318041494669841e11c22fac9210be911ce2b384728b0316042a546558cc6120a310cab915c5186e30d8621068d16466cd820f1b3106f62c881bd0ca634420dec1bd1a51194e68d8d1d1676341a328cadf0df62a042ae81390f3e11c22b8c2e90ae1193e125848a8c9b18f4127888e8aa71bf456f41b9837206d4579422f8aa608ba24acaf50eca2a1c25d447b95ce11ec5d084948c97250413783228c9333d421e8adb1a4a349c0dd86479a0e10ba321c33f11e919061a982730635137613184dc883f03f40b844038806107a31ec81915cd18ee3328a4f13b518d602281948c67233457345f58ffa097a280cae7051e05c4407849089c30cec57944dd866a0caa1acc4e109ba35bc6b88d671ab62cfc6ac42fb85f612b4574424986b21402116c22d049116460de8d2a8a0317d428042598bea3ba2126c24d0b22096470f462b849a386a309c24d1c31083e56d8adf0f66083c56b43c3878618d2307c0150c65174e03b86128193032456f45cd8c1e2b7a2e3c0ad0ba5165e418859686fb171c56f403784e200da13ac27506f916de02b862a89fb22ac1e488b509f914ae1f185b686ff0dfc29545c9825604ec2e685c883fb15840fe4209848e082221ec43b0879170656c809b01ed11162228ae086ab0d54573457f95d222fc54b857e86fb0df42e0425d9d4e097231cc993131a11b231ac15d0cbe1bc43184633836e1702318c63f090518be05280930d7d18b6407858b02e1183e31b8761096d13fe1bb837902b5139656f860f08e10cb6272819481d30d4c19640b7816e03a456b44c7898e13fa315c0ad02ca00d2313c2330bf20d740dd8d068c332b9c22945f79d260c5e2fb8ea5062d042e0858ad88c2f1c0c380815c8c2b326464b810b15b1184e1e187f9094d134e71a8b4f1c6d096e269825a8aef25942bb42b9902e0ae225ec1070c3e2b5a25ac4b5171212f2308ca8d15bd150e37985730a85079652681e481bb037456b460f971e0f42306cae11ab2115c305cd631af1112632d8a570d750bfe17f8ae087b335fc2248d591ac50d4677f8f0107b20d42304cd6f01be35c209cc13915b516de1f0815f13fe16da303ce971e0e3a9c77b825d0c0b17d47734603935211c2300c55902e117fe0788b1d01e514ae0b6852a8bfb27945c589de8bc31e7c2ae849e873309941cc45b7800605c20fbc815094d07ce57081f7163207ca2d1c80f06c1158e56d813903110ebe09b83d5075d00be0d4802f01e107267108e3f1c82111c70684c8820b346c68e81c50392057a081c103020a2bca187cae909020c3a27ec17f02e1116e0578ad701d20872058c21d0b4602c456b425f8b9a23ca121c45b0b6d010e12f8d0715ae010c6368cf50485135e22d8562898f131c27e425b8bc2131c12d4317898e0c5a21dc25f09ad08662c8843a83af097c2c881d7043238aa124c591049110d612f81d7086a363a126c5910499139e2c884e6837f097c0df422b83ae097c11541bd84be06f211dc25f0b22075c11d44cb83ae) (ReplayFast.packedGroup 6 0x19be56f855d151617d436342d585e60e0414a846900ae16fa0fdcad9053207ec4ab89b311e10ace1fa825707d60acc14e82a1007201144ab8295071205ec34c42c587e20fac1fa83f7149a154c37c86f70d7e12a434c8173052a0e0409984870cce0504259857b0a2a0b6431a86bb0da20622161c1310d8d047e56f879f15ce288440b8adf0aba2af41f98ae9061e0fd412b83f107d6293408f8ae701ca288440b8adf0aba0fcc574830f07ea0fc41f58a4d0aa61be437b86bf0d8611b4254848d0912184423e86990af6145425982d50c6a223c4598af3053225ac00386431566085208fc11f05860acc2f9832b0d4e0a7208fc11f167a11d430880fd15b21aac4ab8131058a0a4a08fcadf0aba11b430880fd08e212ec573855d102e047c05b8ad9164619ba355c32316460caa353c9570e091a66159857a8cdf0cac4ab866b82620be22f9c0b70b420484110455f95d21b0c23686870c221aaa25bc65b02321a8a1dac65b13de1a8a0ffcad906a60ba43cf80b7095205ec33082950906171c02c8715090a03d419784fb0c4a12720fdcae905e62b7c24786930506130c14a846908e211e42df80390272013414c83a9073e13841da809b03fe086c0fd44a78ec2157a218c95705310f26099848682132a7c31d4031807202ec01840e5907e00040398109131e204c2cb84a7034a174c1f583f115be15743cf83f504ae0fdc1f985c5086229345738abd0792095c2e28ae901ca07340e7815b00721a2456c442989760584308866e87932b843778a9f13b60f2430888e7074a0d8409c8733096d0f2625d841f0e660d8447082c58b762254048868e81cb2ba4070838101ca18442368295079103965738adf0aba1e7c2188ae901ca2b6423482c5023d0f2601c868915b10b1614a821380721a2208fcae70d860c8c1108aa112ae131433585bb1131039639b83d1021a03943514109823e20fc0398ae907e20fac57388110ba62b7c3cf855d07920fac1f8883f00e62b9c40885d315be15743cf8abd023e0fd41f98a4d08522b640848ae10f76179408a845b051e0d542628213064a255c32188f70c221fcc1d2817102720b121e4c02b131e07dc24088ed074a0c4609c8470858b1d8c25b4109907e204456c83f107d601cc2e98391084e047c0008ae907ea0fdc1f98a4d02122b7c0e681cf0f3e15740ad8469055a1fd450e84a6855b2b7c01c85bf053a146c34a82b50e6a25ac07e80eb150e2a243db8536823f0fc41f9855301c200ac57384270aa620fc03983f107d60fd41fb83f3149a20442e9839102122b843778ade82132b64070800115d20abc2478adf09860a0c2ae84790d260a54234810912a217ca084cad9007216fc14c829d0d2a0c4427083c9043604242e0402b931e165c574883f00e6204c2e98adf058a1bbc570855300020fc41f583f507ee0fcc52682570056184414183a500a211b434381330cb60a543988ad900721cd2015c83f157a2b7c3778ae10aa615743cf898f0b2e204c08f878d15b200ac39e829d0542011419f849e823f20fc55e8adf0aba1e7c4c785971026293456c802b0a1e1cf435c82a1014a028439c402b949a263c4098adf0aba16645738597107e069403985d3094e0004574811f15d211a409984870752199c0a089e10d0e28041f084c102e20c540be802b02bd047e147811f0c860f44192832305420a6409c84c5055a0bd401c86a702b6050424345998cb61cdc4f0810d07a10b164c788130e8a263c2cb883f00e6204c2e981a5094e00041628ae915be15743cf83f107d60fd41fb83f3149a184447383a500a204e409984b70e620acc39b8ae90b32073c0ad80390e6a2b622cccae905061a1c573865b15420b641b0854d0b310b1656c8adf0f3e157425d8471107e0fac1fa83f3149a2af412b86990a1e1cf414e82a1008a0cfc24e82f90b76189405b8895058a1cfa34ccae715be157425d80fd0c021b1c08f833f016e1a6414c474595c218ec54f8ae68e8311a4190473f86a603d239ec2b3116a153239cc33f0939047e5738601051e05c419f80c1064a131408f473781da04644f0473585b21a5423484848e632ba414e803902b6073c14a846c8e5f0a04573457b82ba12a428a85f10a6514d61d4857b00d70e9403583a884af0cf429a406995d211e423a8069075908ee11487270dbe08ec266872b04ad1146228822c825f04bc243472d882a0a5a395c4d31c411ca65738f4b15423d32393ce4b15ce230c72644d9845234f426c43d99ad20f62392c2b716ce0a32390c0b702420c6a38ec767040e2b82387c4c511310be63898467093e026417c46c788e20be425d46ab819a11c22f8c4ed011e022431a841505390e0609983808afb1fec36442299a62154c69941fd95c2356c6b385f081c32ba424082e908d902ae09280ab01c22b9c52784b30e1e1c743908ae903fa098c11482f703fa1b4c38e870f027e2b7c100835315b112ce03885150dc508a609f86d304be23e456b833f0dd22b62100c2a706562b5c19f86c683fb1c842568ae88253252c1b240e18e422ba42568ae7101e2b8c369872115d21c74055870f027e1aac042807f010e038417b88f304be23e4280820115ae0cfc56c84c50afa02bc114832503fa09bc25386be81c32b9c40785fd0da61c84574871d01561c3c09f85530d861c94259815d01c2)))) (q (q (ReplayFast.packedGroup 6 0x26cc1d48103016e167c25486e101a205ec06684c500da138408c80c9007204dc57481d30766073c08f4137887e157c40b86a3089e073c1f0825502b607d4200410382722b7c17c849f000a04ac385829d0ac6040c0c241218576165208fc23502b5032609c80c90ac5046623881390b8a06e40c488170d4601144ff849d0d1e1b1c08ac5bb1121040e016805505b6084410b82e481db2b9c0728ae907e60fc402882f70a5e2b7c2ae879f0c2222f445d83eb07ea0fdc52685530d7e0abc260859f108a0a941c4881704ae2b6435586eb12ae127c38585f10112165407681c3036a071c22482d881db06242b1813707a20b64076811913b9039657483f307e2014417b852f15be15743cf84790c220c3c45d8ba107d60fd4072805115be157445e86bf0206254441d81fa82072ba41f9805105ee0fc42a984c115be22f435f859f0aba1e7c45d83f507ee095c56c83530d561bac37089570436119c24f81110be20aa4158848b01e611a40f683c881cb01a423880e512a215f408182f9016e04843704103854e0d4c56c40e582720fd41f583f3085a0fdc2ae879f04ae17cc56c86ab12ae138424f870b0ac6032602a818480d3038c214405195ce039457483f107d629340288ae701ca2ba41f883eb07ea0fdc5268a21023e254408a811f12a2288457380e515d20fc41f583f507ee0fcc52685db085a2b7c3cf855d03f601a4174853b085207fc56c83530b8e02bc14a817b039a04cc24384a9074a01ac1d48667143a0874308847d096e06ac06481030b8214ac35141ff87d60fc456f855d0f3e2544174853b08520bcc1fa83f715b207fc3088715074a04cc14a846902e6016424284fb058907fe1748adf0aba1e7c4a880fd08e204c417c859f0b3a0d7c0ff406981ca288408f895107ea0fc41f583f315ce2b7c2ae81fb085a2ba41fb830f0a7601a41738adf0f3e2ba459e81cd039e11d4308847d15b21cd41a984f30566171c057810302b603d415f848a85cf0fcc574830f15be15743cf83f107ea2544573846d0c221cd427982e715b20d4c55e82a685cf15743cf8951093e0b9c05b82ac822b2af456f879f0aba0e2423282e905e614ec2148115062a18445438a89074a04cc14a80b3006a146c2ca8ab505810c5617487350b5904561f583f115be15743cf895105d214ec21482f307ea0fdc5268ad90cde18445438a890e2a0e94099829508d205cc40b82c509f6121428d869505da25ac160405195c201444a8862d106a2af456f879f0aba1bbc18a8ae115d218b456f86ef0aba1e7c41a895107e20fac1fa83f3149a10ac2d687bb0786045421487630e1e14fa18ac543102e10a43b187610812226439882e90a7e16b2028cae115ce2ba41f883eb07ea0fdc526825715be1e7c2ae86ef08aa0144114872715ce2b8456f855d08aa388470683f50d5a10ec0de84d91ab2115c26f8d3d1a8635446b38d7d09c6139c377879f08a639cc57483f107d60fdc1f98a4d08561eec08a86491a7635343068d930472184c71684e907863b7c1c885eb1c86395c27884f514422af474f84c707f60c5414a817b095208721fdc7290e4e3a7c76f83071c422b7c3778f3915d20ec4308848108e2397409c8e6b07523a043388e970a0a09743028ef71e0e0d241818589061a11842198f031de63b8c18b8e931cfa399c72a8e3f1c5238541168d851b19014654f88170a8610a43b1876114422af456c83fb00a21844231847102720ea422d813915b22b9c54f83f107ea0fdc1098295090e199c50e81e488b71eec33285d508b627721fdc81707ea0fcc52686ab066a255c3018899098a0fec110473782f60a52398cad9098a205c1fa83f3149a0fec190470f89020ba41d8462d95be157422a445b93fe107a028c3a500a204cc18a829487f7116c50e83fa8c0716ec1478171025623da2a1cadf1516180c34c431580720a6414e831505b216fc28d859487630eb41d8847487872b7c377855d0f3e2a2c07184710ebe1d9431f84a90a860f0c1dc857b156a2acc29b84b288ab2b8456f86ef0f3e0fc41f583f507ee0fcc0e885db0f762a7c22a85470c5a287431d4699953e25f41e9c81713c90b061e982c105e1013602684848cdf03f409880c90e6a0aec279868f0b29119657483f107ea0fcc526830f102e14bc30880fd0192119415d870f054d119607e813101921cd415d84f308c914be5748475167a11b2232c68f11290e2637b86bf095213b423242d5954211ea162c49f071212a41af866109050ace24f82e7016e0c82156cad906a60c820fdc79f0dee1afc25484ed0a5e172c56c849f0a36041c1a980af01e9047e5108ae7023e205c57480e515be1e7c15982c50aba0bcc17483f504ae0fc41f583f7149a07ec23181cd052a00e414c8957062a16fc28d85950b762b6439a86891516014415641fb95d2039456f879f05660b142ae82f305d20fd412b83f107d60fdc52682d515be157457482e907e20fac1fa83f707e6109c247869305060a54238803903f50b5656c82d50cde255c18a86990e621cd430883a500a204cc15682948cdf0fdc1fa83f1149a0fac56f879f058a1574174825705420a6439e8039008a0a540bd8133090e12a4333846f0cde0e941d486110d8e27fc50e86a28e6b03f414947318b76153234ccadf0aba1e7c54580e30bea0c2423884a905f1) (q (ReplayFast.packedGroup 6 0x325c08881128bcf184424082c28bcb1e7c10e422f845e05722eacab915d1174e5408ae8892b125456f45c788ae356a207ceff1e020d1c1f183e1081d0e266b78d71040b08141c445bb93da20344f2438182c60e022cbc21f01e1164601c829c8a6b356c6bc86790a6a18222c6cd5b19ea2b6c6bc86790b1a106c119449b8432126c103cd6f1ae218241038205089916266b78d71040e081413d457b84b23bda1b3c367100915ae71a88af1c6d13ce26681b488cb1bc423243a387522d641d1422998d633d427980ed000a08a22afc3e30bd5153627f84008a87164c2f5453b9c6a38dc33d82ca8a6b169c076452b8bd6085a04cc099093d134e500852a8393019426981c88a2f05fc0af42399b2208e227dcd2500a113ce6358ad719ea2b6c07682330b26106a278c3e71a39139671f80648907120c780423f84ba3a4c11f421b9c8613d402284c71cd61414740821a89c303b46a744df935e26ac478423f862e08fa26dc0ed0895132e265815e89b3112c38644d79c7e019473344cd9a36347408284cb82fa0c6210dc6070435122e73e85f685433634116411382262bca14fc2a1161a0a7a242c56b0435120e1f083e302bd0fa64be8a4d07d111d6147857902e20aec5cc87fb094511963318630806f015c056803688c316dc14a4409902e1a1c1528408879718dc32b8482870307341c042c187960b0222dc65d1402277222aca89150e2bd2227c2950641112632289b4842f132410b443f8fea07da091c13502462782177c2ef13c910e649285ec886b0cf414c44318bfe2b62214c28501e900b6262802c86370c9418d8642805700ac56d44278fe6097a187cae905d20c3a210cd6f0e3a35c21fdc80f07f51046052849c881303bc4f244039c6a14dc71b41a590120692188c3ad0752184418843fb93fe2772095c12b11dd0fde57389250bcd0ece38183b287eb2a4c57a43f38cb6280435143f193fe128a04cc099056d0fae1a78331064902f62ae8a8b01790f964ab894506450f0e32f86848213205c08443b38ae608ba1cdc28f0ab20e6a156c5a105590ec628a8194874b255c4a2832487231fe428b40558aba01521c4c71d02bd0d7655c8ae2869b2ae4571414199ea08ca097c141025d0cb62fa860086331b4436c8170862b1424196815c861b0dd44f2834d101a19740b843039ade35e2173ca9f03c90b9604980a50d7101363928431056d00ce019804c8387070c10b42e381261272170c9f713fa2bd206ac0d502b90b6e5d088ee859722ac0b8402b80562b8a162c817153e0d7c31d42bf8ec61d842c288a902e10ace053854c80d7145431a406788c201aa031c06709c22bcc031832485532ba423c84890985095623c847d15e5090e3088a8b074900ae55c802a845308a437e423f8e521a32119c2290dbe189a115c7290485010e36f82290085086e39484d6842f1c9c26641d784521b7c2c881d684231b7c114843483ff1c9c27841fb8e4e0c620fac6df0455070e36f8229099506d636f8229082104de36f8438823f1b7c11485fa82331b7c11485f882071b7c119408d8dbe0232076c22906b9039611486df05c5034e11484da801708a40058d3f1aad0346394830280d71ca418640658e4e3952029c2291a7901461148d3a808b1c9c72b402d8a3603d2015c02d15be011418483f500ce2b9c40b802b117a2304032402b8056167c2ce806b095100ae016804507d62ba456f855d0f3e0fd4033802b00a60ba402a402b87e20fdc1f983f5005a100c1f58adf0f3e2b9c0158ad90aba2af403386ab12ae014441a846515c20392036c06d0d4e0a82036c95109f6127a035c3b90ba501961dc857a80ab254429d404580ca0fc41f583a915be1e7c3288ae90aba04cc09c83f107d60fd41fb83f3149a10740338403084201941d68611090211c437c86f7077215ec039872f15d200044c788130b2e069414e82a1044e011401c833f02b6127c573878d0bca0a5430082cb0b55014e150895700a3095c382829c80570fc41f983f5005a2b7c2108067083a154c37c86f701c20ee4015857a805b2ba402883f107d60fd41f98ae71176034c570862d15be1e7c2ae86ef00d200b441a840901ca02dc37084c50ac900b61f983eb07e22ba402882f715ce034c57088bd0c5a2b7c3cf855d0dde01a43b18761118222ec5d083f507ee293412b8ad90d56255c19a833b066200b405b859f09521b84262806d00a6184454585d10762205c06a405395be1bbc3cf83f107d60fd41fb83f3149a1394477813901a218fc066806b075214d408c80c9008a1eec24e862f02e2202c0958a21113100b612b8adf0dde01a43b187611742119c24f80990e1605c414e880b115600b43088a8b11ae0eb44ff84a2805b22ac002870b06620cd427288ef027226cc09a806b0ac606141d48053005a015416d84e105c2109c11f83e481cb08743dd40d586be198c4ed40d380a22b9c45d8ba115d20bdc1f883eb07ea0fdc1f98a4d061e14bc308847d08f22b7c3cf855d01ca03b403480fd08e2040c4a8857d106a2b6435580d5016e1b84036834f15e6032406984fb018a1a3c09040d592a204e43cf82f901aa034c0c2410387e60fc4574805105ee14bc3088adf0aba1e7c076847102720fac0348ae701ca11e423e830f11762e8446088bd07ea0fdc526825715b21aac4ab833111de) (ReplayFast.packedGroup 6 0x6fc67a41f98e1607e21e5c5a315cd0df638a83ca8423084456f434180e2161a074c26301d1035e1be80d6809b013456b411986822b62072c11901c905b60b687408b231644571452580fa1b7a18ac52515bd01ce039831483a309940e8454991821522157c2af15d112d655e8ae2887f22f421f4261896a2b8209dc26102751b4657086d1097d09e60d5873c80bb09e402e43b391820eca3a6c4ab04d6118200ec01d003204123a5c023003e0412293c85d1c190b3e40785fc807f00fc16742c381320b0a0c1c18315b50a962a982a514ee1302167c2cf0a4d05060a08ada86830d4c1a0474986e214f23a3c3730a79048652a812085db145452a82ec8c9f264c1b88a4d04a508d65738a9f0ada11ea09dc24f0469049e093813b11210e661ed8ae286972644527834a846f08dc32742df82be090416f406d844e01b206ec40b0032006c1cc408b811603723a2c7b70f8608522c3c6610b0d0bae1758ae88b4b35340fe8d690b491b3652b86cc864302dc190434195b2056c2348059005d0396356843b1a2213ec6a780e506822b7a2cbcf070846177a1a7c17b095108460da8210823f356c08f42e185c23bfa04ecad9013a165a0c5c18b15b506e61ab834f03711d060ad85190d111cfe56c8c830bb204da2efc34900ce0f6c06843438686177a082c10515b51cf604f80f08e73131444742d595ce205c16a47318a5a102c1ff42eb891e0baa397c9570d5518be140862e854b0a945734729852a1c72393c1fb09e903a619e829501d11c9605983228e471ed410a435b891a0d6c00442579302095a38dca81065d0fde5738a9f07ed14d647b871b11f105be197828f0a6905b60b7816c8ad309dc2b445cf9516173a390c30b13cd0f3624783cc8e3f353430582a083a3102c0e8471d86a61d020b6c16d02b50ff66a18d4d07fa2b7a2fdc5fb0b890f6e2568ab915d1044664c8c97021e18541ed81108e2327945c689e08cf3184c33c446f814211ba276cad70b3e13b2372cad718da1b92387cba10d911c1672180448e071c3422b8ade8cd3111c7064563830e158c33442bf914e0afa112c02b044a2b5a37ec33d0d55164625485e486670ccc1a7832684cf099c2c8460d9a9a1832378c55909c51b5e14786d704291a461eb869088ff11fc5cc83608ddb2b8c3cf85a106051bae2a986fb09811b163628ade8dbf0aec36f4693839a1a4a32cc611150214ba2e3cae10f761bbc32c4451806e0a8a088c1111931084622885c7042110e62ad843881d302bc07446e98c5638b236fc50f11291b162ae879f01f9196657086590ec21b1236ec2bb0af2143c2ca46d986120572368cb790625189e2ac86268d9f19940ce86bd0d2a05c2292c6ef094e05821fec4430681035e1fe8525041e158406b42af839e0aba12bc7f903ed0896135825681a3034411246cd8cca19d2181cae30dde1eec10e420d841a0c0a362c31316f21502353c60d05411a5636686cf15e913b656b895109da1782347c55b0ada125a346cb5b08d902f656f86f70f3e02f21c8c98507211a1e0468c8281b7041c06d4685811a10ba33cce2d0cef390c0de446185d20cd435543ef815e1184191418187de060233aca9f102e19d2338ce831d2d071e68d81c71a3919ae570821302b60a260e782888303188c0c0453596ea23da0a7cae108d2053c0f9428995c2087c144420d9ab62b8429a820d0cf10ece2ce83b289e313c468d43199a360c6468e44e7852a0882271c171051e125a1e5c7110cd50c562cf806f06290c064a28300849b264437b83ca8463138c12641a3834609320ffc1a309cd03460688230808b01140ff466f808a39b20dec0451cd5014e0de805280a3349c02842f98e220be2156c0b7055917962f28ae28cdb1bec5714391917a0e42307c5a10e4112ce03784b28b8b123c34344a18022183a1b4c36902ce101c2e2438186f20e02089c4a1022511964c1846487871bc41e142038272080a2fdc07500e20d7a10cc5fb043118be1af862e8adf14543dd856e8c830ba405f42ff95c21c0c2b987bb05fd166e3db859a832327ec0c842fd85d20ce42a840838c82073c17486410aa2027417e808288332b5c24e866d08310b861708f008caf2b5c4a885e109da1afa328c3a5042709b41094355898a0d52324c66305cd18fe0e681cf0bd118ee26285648a9315cc2a4454b8a960c5a0f7c6a313ca2a840f7463782ca058c0ad411f823e08621eec263067a1c8c5aa86e884270594109406d80da2b5a1edc3dd07b6057a241c4831dfd18d6322871e8c633614150444595c22a7c3dd8444874b0bd43184301867e0c041d24631852a13fc1c042cb85961022036c06d05390ca6174832886830d0436e45f3935e26ac12f454b9d2639cc73e4409851e0dd42f9817085670acc2a580a305190bbe20482ee83c30ba40f0422d8fe623da108c211045917862f08ad68bcb1bbc2f245a3953e129c14785a2890b1414242462f8d8a10fc0ae462d89fe14ba313c92511ed181e0768442847f39f474b823e8c03112c26680ec8bff259433b45fb9a86047a26ec2e909b917e654f8815131e18ea2f9c80f0ffa128a222c6650889062e0c58b07031117c6324805080cb390403244139362267c51143418b8e35e2194c3350651083607680050dda04120c9cc99021e325a089c41308fa0d0410681928223))) (q (ReplayFast.packedGroup 6 0x7263b6888e8367156c3b18925092d06c60e484e48297199c0a6814b05ce2b820d6c6f108fd069e55a8ab3058106863198ae880cb1394032872b0991067e4f4818e833309ac25583fe830f326464b8615097a1a6a0bbc0870d0100ee56c85c1013600ea0bac6050b2d0596570848f077d051e16c872c8283169411c40f7822e03bc35d40ed8a42074a073cae10da21efc39140b1848e0892025c1410895010e34a81ac804b13a4275872b1c5900360068ad8801f350c2d2400d801a2af4571400d990602342f883fd001a33d40128cf5001a320c04685f115c60ff456d81bb01da1b94256800f18d608cc64c8c970c4a064c56f861500961eec33280b0804b341c012842f04522b7c64183fd0bb2010c57187bb0ade17942ce82c515cd02c637285e50b3e16741af82e715cd003e641808d0be22b6c0078199015e16dc15140ad906a205c20b876880b70d4c057818680af078c0f380f080972b8428e8784804b2b7c67a8adb0be210bc3c283c101d900360128ae11b0a0a845718adf00b600343bf8cf515b61a1c2f883fd0f0a35bc37a83c108420754076842f1a0e059431883db0d0e33d42178d070dca2b846a18adf15c61a1c2f88d4d15b605940258295190629540cf8d5b1ac6182c0e7879f157a02b435a805718d610c405783ed079a131432640ad95b605940258295190633d42a980b10bd203dc11b8c6b02be064c39e405799ea1cf42c68193089900960068cf515b6009456b8c6b0d5a17c41fe8ae30f7636141508c8304521cf42178c990c2a064c683816515be18c43cf85e5000212a42d781a1083600140af814703b61832012c5d919ea2b6c0128c6d0d5a17c41fe8233190500a6356842e804b2b7c0068adb00961dfc67a80e702ca00940148d0715c6015c2568687085e1e7c5598ab5190615c42f8830315ce0ff42dc85b501da346c68e85930b4e05d40bb86d50dae02b2073c057001a012c057877d002a039a0d0c5530b99016e00681a10052016a0d0c00d190602342f883fd034233d4683842f045217640218ae301da169c56f879f15b60f043c283030b6a16e437685530f7602c42568d1b02ee05d42c9804b0efe15c4573828f00b602b632382f70526005e00b88f680b7320c04685f107fa33d400681a11a0e10bc1148ae30096069c3be4057957a2b8a006c6ad19ea2b6c2f883fd15c6015c683842f01da2b7c1e08785190608a42ec80430362003402d800f0bd1016e25685a70b262af4056803502e61eec2b88ae70aba0a3c2f2805b0b6616e432f843f09520a0411641b18be218c457183fd19ea015c683842f190608a400781a7802a2af405780e6802f091c121400f801e005c3184199842609a431840578be2015c6c2860d0541065e10984e6830f09cc02e844e81ef084c073c5e9095a0a8a067c8350db9032e41a857880af17c41fe8adb0efe33d425a8c830f0e17c425a8d850542350c6a6860b043e2b6c526877f015e03dc02b81a7066e032c0678199030d015e10f8d850542350c6a6860b0e4a02bc0e684c5079a18f402b821f02a203fc07381b10366092c109852080af03ec28d8057111e0a5425683ec81ef03c407b8197019e032c0c3478798d61cf456f86150326326464b86250a3a1e140ed8787000a051c0af47878aa62b8c56f8c990c2a064c64b86250a3a1e143dd85e50b5e1e7c2568621039a1b1c308852f04260a521e1c7bb078616421e6c21f015e0f340e680570a420a5420043cd866e040407f839f07991c9602f8353086112d656d8ad7096a12b439281cf039a17a2392c0af039a16dc151421b8c2613bc71681fb0435191e0468011001a33d456d87250426191c114477f95be320c04685f107fa2b643bf8cf515b61e1c1b5899302122b9a3c3c785078203b421782131a0d1e166ad8d431b0a1c7a106c20d05411dfe1bb877d8c6217c434346318efa18c228bc6150326145c20d477d8a4218323bdcd1109f51c962f4833d0e491dd66c282388c17079c0ec8d5b1ade182a1fec3fd1b0a0a823b9c9df174e27723b8cd671af913660a084d88db7346c68e86d50db62bd22e5c55d0b951176527845c830704e40c1476f95722ba23b6c09711311dae0b884a70ada1d723b4ca9f0ecf0ecc06a475b876a05c23acca4f0769147637a844d0c11130e1d4847089331bc454b84c2868b0d14020851c809b1d040264227853a1c2c11384988bb7101401583fe8a470dec2ed43e78de22a5c2918ae88783347468d8d6f1ae210843c083e681b32b5c10783c101b116fe38680038842000a2cbcef70a0e165a138c16b04e216fa347c6f1152e1b0a001c4570c122b8400186f502bd10fe253828f0d1e05c220bc98f087d07c62028a4f082d00ee01d81f08eaf29341dc8a228c1b2b7c6a1860c882f105c51143a98aa61bec0e9436f82660dbc1d445bb949a16ea23fc47f15cd1d562a382ba8bb7102c13285da806709fc019408b8672022a3a9c26b0e611c561c3829486e7056c1b983c8897f2b8433186550e2a12fa175cae909020dac17541d183a22b6a346c74b0bd50e4641f8390878b2ba434683c48ea3186c17047198022003c28d87190b7d0b0e56b85a1128a1e7c2ae82c308cd022e56b82850116057a3a0c70b05191cf61198ada8de32a8457342998c86091c14c46df8bb22b622d1c08500f60204378458780a6) (q (ReplayFast.packedGroup 6 0x25c5708ad90ca22b6a04bc55115ce205c526859f06be2b6455c80b715c2157455e879f044213141a983ed012e000445e82ef0a42084c56d40978aa2167c35f8ae70a362b6c04b8f0f02ce06e204bc551190633d456c8adb04261054254824d0b3e1afc05b8abd04420d4c7108d8515ce205c526809708a60d7c31e8ae10aba3a7c706879f0c42073c31f8521017a18cc27f86fd047a11c46358311019a086c2af89e08c432b9c40b868f06950bbe5738817149a1b0c34782ee87db072413783ed07ca092a2a8cae715b22b842a8865115b515463cf86b50dae1a3c2a8835f0a2915460f286b281df205c52689e501de0792096c13302590b9e13783e484373b7c7398e5d079601441d58239072e125c0fd84f5098e356c777821b047e103c6b181930879086e1d583970472086a04bc79f012e1be42ce86b50439025e17384ad012d0b9e55c8ae8812f0ba431086ef066a2af435a86d9016e167c0f0855104420d7c573826f098a205c54f856505ce293438880970cba04f40b885470c7e1ada36cc6210d6a179235bcae7102e293424086390e220b9c077813d02e208d2310c6210d6e167c1af83db0db118863108ae88db32af405b8ae1066a0ba4191863f15720ba457086c30b8a1aca35bc6b715722ba236bc55304391ade35a879f05f62b9c17486b70aa6120431c868f03ca1aca35bc6b50f3e0872356c5150db10fd613b84ab0e9105660ac83f48d372b64234809d02b51a2643785e08d0f1394273464d8c9a160a340c8bf0e3518b657484810c5910662ae879f0c5e05ec126829508321c2c344464d90ea1932121c353048519ee04f82d487c31bf41f04679855a0f8233ac3d7074d18c637486308cdf184409c83a6890b19dc2648e5d09ca118471482631c4106f670a81bc87c31cbc24f4047808e0eec383423f9dde397476f8e7315ce1b2c33b8e811d2e08fc12e84e50c0a38a42428e151dfe3c0434e83e113fe000a32fc24703ed15ae71a8e370ad619ec45588b30c46107a2b1c3d3054506e656d8abd04d60da41b885db048e07dc55c823d0aba02dc2cf859d064212a4138832315b20d7c0bd864906760a440ad8ae1039e196415481b90ac507de45e81f68c571384315450389c2181a048c09301210d8e4a5849483f307e410183630a05194e05e84710772104a0dec4b50379172e4a885ca8c9b221471b8e210cf1191e1bc869681230244146463d95723ce2319c4ff0cb1188e3df87b508a912e60c9820683072b7c54580e3030612e2210c2170dea108434f423f9cba114c733823e861f12ac187461b8c360d1c31182e08c63116433b462b9ac6117a0bace8109ee3a5c263825d02e9184e2298e751cf9183640981c88b971e7c2e5460b8dc20c6a2ffc4810a5d12f632a815c893b2b5c25e8557093917c601484db0e1a388410b81870475110670b84408bc709ac2ed45cd80ba2b6a2e0c44b09b6185427845b794ae1c022dac26b0df906662058198808b1c142d780448b67014467a44eb9a0e13aa0dec677037a16be3958e288b2f112c386446b8592090414e443b827e1b4c47b429f84820a7a1c6c99306d61922028c43b09f601443298028863f13142358b5506490c7618f831d01d90b7e1c682de88bf350c2cb8ade81b72b7c377845f01b606ca2cbc69d0542115c6ad84da8ac72b6c20a85628307083c0c1458d81be1de43c188a715e90f4e57185e904da098c31f826901660cf41e983db02f20d7c526829515ce205c2ff8327098a0ae428a43d3852a29340bc826f0bba2ae455e83d30d860c9c57386f10b8a131440b80ef0572030c45e851502ba19822c3c6f1091e27921e9ca4d0bba2ae43618ae70de2123c1e9457993de0dd4147855b0a9115c627d85e30119152654588f28a4b248c34a86d682cb07340b243ab88a207f215fc2bf094d0e9e1d58b43074d1476137833d10821aaa046c08d09f60144329868489d70dcc6888051079b33d43424141879a05020d1c43d19e901563ff8a8b0e1e01520a0cd8502820f2a069c0d303450506227845106b20502274c233098a11ea1cbc44f08a20d640fe8396837b39140de44e79c8a19ba022ce4500891326721866e804b18ac01244b58c5638ba24bc61300490a866bd82a0890f161c6a844738b0e354a005c5870015014e0298d5088a3014c6a9444f80a6002a221c73d0885112e39e844a887b1cf46a7443b8d5a10f21e5c6ad08750236046843c87871d841e5437d8e260df2076c0ed15d10d061e18ae2858709b438c421185862b7a072c0e5042101e603c834083ef263c0fb40d98f3e0362226c07b0a4901ce038807282c72ae4574414d82c60532217c8c108e506ce2b681b2806702ec01944179072105a12bc8bd04ad0ff6379854882ef01f40bb43cd990602342f843bf848e176a1bfc26b095611420d1c35906fd05060d18d4302810e5e11c81a286ff05040d14373811a10ea195cae11ab2115c3b841f595b2320c2ec81f4865326c476f41b5848e23ba0a6c14d072d047e0da811e85c7388471481b0813b2b641a9809c858b0bc457a8a47113107de41f81f684970244171424384c60ca211bc4070a5a0ffa119c33d04d60c92061c1c90185047e381811e813b2b6402f809c845318540c9844d0835079e296837283c723bc35b83430655076e5c0821c83ab0dfc24386670ce9) (ReplayFast.packedGroup 6 0x2f456d80d907d202cc007833d15b603642ee83df017a194456c400f957a2b6c00780bd01b2060c131805d01670e040e180b280bb177405e800f15b6017406c83810ac5060e01b83e8801f2af405e84ad149a2b6c5738817017a0364007888f098a2b640578381032d0366570846515ce02f456c80af05de036455e8ad907ba02f206cc5dd15ce00dc56d8ad912fa293451180bd1456010419e8415102e07440578ae10dde003c447896b12c216140c1856101b226c40b042ef84de205c19e83b904ee19fa0e8c97d144a290c511412d83f613da074ccf5011a320a06bc4c512ca190201bc037095602f201bcad9017a2b6c057803715ce0cf413581d101d2035c40b8a4d04ee223c1b8812d1082066213bc965063d074602b80bc81d317340e8838701d100de56c8ae715c22af425786ef0afe00dc13b85690b9a0bd43a38ada806f12bc5708abd15ce205c377857f001e02bc19e826b006e0a8c18f817b0cfe29341dc888e858f2b8454f818d0ea9003e023800e85132b8437782ee82a32b840a88288825b0734096409d813a2ba2010ce2119062b6401085f085170a2c16343af8ea2187430d412b95d20ba42ff41279122049c09540d780b6035a1d2c00b06b2350c24343698336103a1a2cd430e3d0c3629584ce85f71ff4477408b830e0862010c21702ee1bd42f5401f899216bc27340198042007c00c8ad7015e022a173cc990c4a325a0bac02503aa07ec0ba42e3805206e216ac6950d8109ce15d86ff02e1087e256822a843709541d341d59c421ba406d41c38082105411e8434837709bc41a83448363385c71481b0833f19a40e141779ae205dc6b740238046008434f419b80f601f429d4147810a021c29d401b8032006c34f4097851e025a06dc6770cd206f206bc00f017b2ae4574400f95b6003c56b8ad9157a0f72007cabd017a003c0e68ad703322b62007cad715c20cf40208141157a3a7c55c8f391516119422b8a4d1c4225f40dd80bd0aa631b41e58ad903ea02bc27d8d8515ce39cc6a180d7001e205c54f839108a6036c6a6819f0a761a9c38684ef0dd2385c1718705090a13d47408e9704ba09240cd833d1ce62b9c05780411d3e388402b8f0f07d2383410b8e691cfa3a4c18b825904563b941b5841504b6133c72e86410d16120412284c50aca0ebc0a3419b8d320c344f58093012a1424056815d0ae619fc2748961110625ac0cd400f88a2003c3ba419f9a862b5c56c85d919063564636844b19e902f656b8abd15b22b6c05e8ae10702066619e83d307dd02f655e8ad715b22b9c40b8a4d12fa2b6c1c88465153e066405e8093012a1424056828102ba15cc33f847f12c2220c4b58923033502f657383910d5a1bbc573881707fa23042b987910179066e2f78a228333084c57380af0b6a0dfc0b387150266075207dca43144a067a02bc42b06f6015a070c4330bbe2ae479c40ad8f2e1ed43af84b0812f155446085ec80af059c0cc4047812e2b9c056805704e6011a02bc0ad012e2b9c35a86ef00ae016c1b58ab915b2074c3288ada80af063402d836b157203842cf859d06be2b642d080b70f3e086c56d814d043d011e04b8ae7102e293402d836b015a1bbc2cf859d06be2b6405b855d0f3e146c023836b15ce2a7c02b84c508f61cec3a784bb02c2279c30881390ce9011e023846315b6084c20a829502f61a5c32f84a8808f02b404b8ae7153e1ad43778547031a205c526805b06d6167c2ce835f15b22ae42d080b70aba1e7c11084c506a60fb40cd828f02e20a0425f866315b6279c20a8135027a011c07d42bd84c6183a139c465072212a210fc2130529086e5738817149a2a7c2ae822109820f1426283530c220b541f684bb0e6615d447f841f13ce04d409e80fb91de0b9c2b240ad815a2b8456c80fb0ca22b6a07dc05b06d62b8407d81cd0c7e025c0a88ad9157216742ae879f0cb22b6c526841506d2084c3358653043603b41de8400843708f418840fb80b62b64570848f15721b0c3288ada812f025c056c05b0dde2b84247855315721b0c56c865115b5025e35a879f043902261ba845c80b70f6c044859d0b3e016c57486fb057a2b9c041cae9152e11da02dc05b0112025c570859f149a02b4573405b8a3602242d080b715ce025c02d881715b216742cf8a4d106a18bc0bd8adb0106072426281968107167c573859d0c5e093456d8ab90106059c1b8830f080e03ec123802b07fe198413f85310bf6027207dc28f12a203ec17482f702dd03ee32c86c88107016c52685a1016e2b9c2cf859d0c5e2b6c0bd835f106a2b640418a22813b0e943614083906a065c42e863a80b702dc5738ad9043e0d4c0d480b70b42027456c83530b3a167c4a8862f02f62b6c041805b04e60ab437082f30c6e1062044c0890d6a2b84377821a81131ad43cf855f05f6025c35a879f0a361b5c56d85f9043a1bec37b86f915ce18bc0b9808915b20e942e580af020e1b0c07a855101f517e657380970f3e1ad420b86570439157e55c8ae88aa3131433d43c38c0e117a032c0651ccd0d866888570831b2b8454f818c85df1614368421b8f3e087204bc09715722ba204bc79f012e1be435a859d0439025e1ed80968373356c3154097812e2b9c2fc809715ce205c54f8a4d0d6a03540388590817b2b9c54f836107860a3c32e875c812f))))) (q (q (q (ReplayFast.packedGroup 6 0xa47108d43067209dc0ea85b10e1a160c032825d086f39f42fb822a836338840d843899dbe08aa14fc03f0b120a7c1c44127901a049a115c165038603640688067084208ac1838eef0b51075e777807d01021d641a38edf03ad0fb61b58282842f067c1f68216886b107c781411f8046051c2df40e98d9616c434380e9098e1414229811e88673c0c212442b9a8616920edc677023d075e28281da823f160c06c825d01a21c5c072c42100cd0056072811f1c2e075a008c011002a15321b0c4eb06e60d8206bcf0901ad08ae784822a884b3c2421944239e0e035a210cf070455107e771851287b3385c25a40d99e1e0362074c70501d1007e00f83d8834713841ec405d8346017220cc67915ad0d463778350862f0d7c18b42998bda0a6206ac61701a90f561ea8ade827f04fc57441a38b66068a118c2310375034e11c80d3037510461a984dc880314b4291428b90be216424f424f91761b8202fc35304c60384355843700be1284127828a836b0a3c30881b486c72b7c2ae895506c50ce66a18cf500a2353456d833915bd0fee3a582288303247c4b0894b03010286050841087e30a04117c4a9045d0b167108d5b15c231ac162802084232b5c3cf855d097611c4108872f06f90fbe56b89510d110f3e68d8d1d038e0f3a15ec2bd15ad067e71082190842067a14cc29911e50c7630a831c87db1d2c2a143df95722ba21eaca8b0d890f1628a80f6850f197454f89ef149a25f42e142798dea1a7200ecc8304ee341c67a8adb18d62b5c00e82e706fd007667a8c8318d6341c13b801d0935040e02c8278811b356c6358cf500a235346b18ae115b61a74106808d020601fc25c401d99062b6400e8286867331ac19c8ad6856f2b5c2ab861f056d0f0e33b81bd0046051c26681b88673017419c83c28737007c6b1435986b211b21bfc70d0782086202ec3c3078233d402e426195c215b43b1826086d3254434043598c221b121a8ca9f0cca1eec3b54349851e25442ae853f02e20bdc32c857c8673326464b86150c3e13c2195c46509510c7e492855911dd0c760c981f4862f05741dc81a4862b13141a980c284a70d4400382e0827f12ac1b8852e81c3098c1098728811b02346a68c6b15ae358c34e82a102ee094a029c05301c1049609f86d302490b3e30a83f309a60b3c20d430f9c1a06f206ec95712a20372092c80f024a0fc213bcd0715b633d4014827685bb146c16e42ef8046180216fc39b02e10b16346821684ef33d413b42bf8046051c26640db9c4208e436580db0cee1a740bb85ea857704242b7835e836306c473342878326047a13bcc6b15ae136c2c9844b0b82021420d41839dca060a12cc0a70519067e710819f0475094e20d844a83c309ac0f0423f8bee18620fec47303f9076e38b8f0f03b5017602e869c84573c3c211421f9e0e10ca105c2bf0aed037e2c688a901bd07ee52a80ce83eb105416f400f957a003a0edc0d91e0e034421180668387142c0ba83071ddd05967718164837738842778669092d069e2888f0483330964283418384b23be20bac6050a0d05963028ef8829b3a0c74c40e99d0213e2073ce811d31038622783588017002c1ac40d99e72135206bcf390691019e79c806681ab0d7c25e403b80762b82013c027063902f648f852480f32ae4571407580ea01e2059cabd15c502561878ae88127076c571407382ca2b8202ec01f0885011e4228072808b177432540378c62075200fc0510879003e0078ab915d100665268252801f2b640078adb070212b402e400f895a011c56c8adb1b0a320c1b98d4300a60cac11c8ae715723ce457083dd028238342298e9f001e006401b8045001e3b7c74f8ad9008e39cc57384530282383456d8d8519060dcc6a18053065608e424b83dd003200dc72e81fb09ea131c2ae879f15723ce457086ef1c420dac02b8f0f01d2007c3538d431a99007e70a81d51c523a0474b825d0c0a087c77183171d2639f4733801f09c901160228ae7153e016c377837102ce1e7c25583f50bc615741d98a4d102e091c0fb80d500e221143718591111e28740aa87b50f7e25845598494808b3c3c0498d4d01d1007e2b5818d0129006656c80471ce638341ee8e2115b63614641837300a60cac11c86cb0282125c5738ab91e722b8454f8817149a02bc2298e9f001e3b7c63681f50ae235343538e15008a13d426380b3003e3a0474b825d0c0a02f440b841500820cf412280d7003206ec14b8565046a13f205ece5d1cce39f474983171dc608ac77c820b1e1e1434070805704660dfc2da8eef098a05ec4618ef305de030c781845b1dfd02ce641837303ea15c46a686a71c2a38a45738ae1153e1bbc272819b028e129c21240958336051c2f58315083e0f5433740939dde3b7c73984971cba07ec27a84c71ab2358c71086a7047e05d400d8368808f12b40238adb0702066456c405d815e084c2b14047956a2acc2ee8ae115b202bc0078ae7067a0f7440b8047098a258413b8327050e230c1fb8adb15ce205c5268835153e10540cb813306f2191c1d18463029a14a422d866705760fec3b9859502e227dc4fe8093012a02b457a4047902e20d45708a9f156a2acc377856508f608d40d382c7113e228415d874301ce1ed43118191058900de174833915ce035c02382b90d55003e007826f006e) (q (ReplayFast.packedGroup 6 0x2a4573881715c629340bb85530d7e00040a18ada82ef009c3288ada82a3112c2214145902e2b8456b855d0f3e0e043288197098a0724447805b06d6054432c85e907ca1cd20a1c3810ca211a434780f7862a0882054cad900522b8c5708ab915ae1e7c137883f0d7e087450d86b10b8a2b6c109809d039e028e109865109fe01be32c821080d72b9c5718ab5102e293456b879f12fa0c2406080a300de211402384b30a2a2b6c3ab81d103e2223c0358ab30be6258405489230e8a196c16a40a995ae2a2c2fa805515c2205c2ae82df051e0cfc2a48299048e26844d6863f052e161c16c814507a2037c0f940a381820c241c8897d156a205c5268ad70aba1e7c21a86bf00fa01ec051818107e20874559890f014f1edc358872080532b8c1ed8d85014e211456b8ae315b639742768e0d0b66341c67a802907960eac11c8e210d960f0c573845315b2320c1fd85b1011619c41d28231025a3a7c12e824915c22ae42ae879f0152230c7398e7d0bee0e241c98a8b0d52066406c80d100ce10842bd81651dde0ca41b584c281533614053884515c62b6c72e84ed1c1a16cc6838cf500520f2c1d582391c421b2c1e18ae708a62b6464183fb0b62022c33883a5046204b474f825d0492145452684b3157203dc5718a4d15ce2b5c54585f50d52074455980a90be503de2a583888117356c26b82bf011502a649287450151029e6c28ae315b22b9c74f80a705020c246418adb19ea0fec1ed8edf1cba2b9c22983a5079616cc1d582390462075409684c71ab62b845718ab91ce6160c6a1825d003a10f2053cae3014e1e4c1ed8ad715c6029c7398ae7018216741af8c8315b229346c28e9f0f2203dc126865b0c5e1af456d8e0d022e076c35140f79a862b8c72e8ae708a62ae464183a5079616cc1d5823904621c9c76f84c71ab62b840a981d501ce0072060cad707220c2425440a79b0a2b9c0a18e731d3e2b8c56b879f0aba029c1598435018205dc1d283cb0b660eac11c823115ce114c72e87271dbe131c5718d5b15c22ae46a1854f0d3a07542c1825d071217dc73e81b1003903065718ad70f3e361457381431ce63a7c2ae80a7056610d456c8d43074a0f2c2d983ab047208c457384531cba1c9c76f84c719062b8c6ad8ae11572054c0ea858304ba0e242fb8e7d03620072053c3a5079616cc1d58d85047208c457384531cba050c0608e730e4e0bcc5718ad9149a388455c8e9f15ae1e7c1378835107e383435f8c83043a2acc50d87b701ee2b8c56b879f0d7e08743db81ab15662b9c6418d8518d60f2c2d983ab0472388470686cb1a0e0e9411884531cba1c9c0a18ab515b2205c5268ab90aba3a7c03e807b03360b9c2d380a3014e060433b8137037211a42c185b102f6097426b83f1049239f404f890f0bee01cc4f2830b071103de21a8edf098e06ec32d8adb03b6075c351825d0c9a03da0ddc3cb0b660eac11c88351c1a1b2c7398ae715c62ae42298e5d051e06ec4398e370cee160c12e83890bee39f426b85b11a86054a0edc17702fe0e9463583cb0b660eac6c2823904622b9c2298e5d0e4e3a7c76f84c715b2356c5718ab915ae0dac6a186c50a9e18443c280db063a136407341bb879616cc1d582390d9639cc5738ae3156a205c55c84531cba124454984030cee160c12e83890bee39f426b85b11a86054e63585b31ab62b8456b854f0d3a0a8437a82290095050e1ed8ae281830e941e585b30756361411c823115c62b645738e211ab62b8455c845315ae157472e8e9f0f3e03045738ae3156a205c5268ab908a62b5c2ae8e5d1d3e1e7c1378835107e1aac70686bf06861b2c10e8ab31436119c04c87b70bce0ebc297836b06f20ddc77781bb08d23b7c1108e73098a1c9c20784c71526141420181da81830acc64184351dbe009c37b86f9062e18bc73986091c1a1c9c2638276804f2b5c571879f15ce15741598817149a2ae410e8ab303561edc0a1881715ae15743cf80b9017613fc32c82110d8a12ec134828f004e0f9c23f825f018205c42e481350b2a1abc4ee414384421314182888f0a361abc15b82d70c7e1b141f2865908ce264c1b5814302a6288a16bc6c306b2264c2e242b7898a2b5c2ae8315051e1a3c16b863f013e0f9419b82b70c0510d656b839106121afc21a44438e1a039a12cc46504ae0572051c0911122028c12c42fb95160bea1b1c4bb0ebe0d8a146c2b7035107e636380fd08e20a340fc42b3902e0aca21aca8b0aba1e7c140815d0bea10bc31a8170814f293c05341598142092c35c40a795b610540534153902e293c20781590292054c35186af1121029e56b850f01320cfc18084c50ce6224414d80a70e8106ee54583b50525061e3328a4f153e042434885c2803f388463583cb00a211440dd84ef0472061c00f440f81de163c2a242e399e60b8a061c0ef01850fee68380290b6606e42c98d0718d600a42d98d5b15ae08340dc83fb07350196220806484cf219c13343bb84b610d2073ce5d036239f4073825d047e0e22045cc6b0362022c26b401785260a3c00b419398d600a474f8ad7037a160c12e83890bee39f426b84410432064c17382070e1a350c26d401b8b62160c12e83890e2e17dc0e18e7d01b2135c068801b00ce103c21043ad8c220fb41b583bb075910f61c483398362122a13bccf51a0e) (ReplayFast.packedGroup 6 0x36146a18ae7082e383418c802880d70fec0c940619242109a014cedf1d3e0f2c2d98397075608e424b8ae708a6397439384c71a0e356c5708ae3157233d404681928033009c0288d8515c6000c56c8e730032320c55a8ab300f602140358adb150e341c635808515ae020420d813702fa2b9c20b8ae304c611643cf841500521d2c36d810504f618744a58241044d00a676f8e9f15ce105c70683cb0b660e5c1d58239092e114c72e8727098e341c6ad8ae115c62ae40dc819319e9006656b8ae30f3e157410e87b7156a2acc0148c8315ce014420b8e0d1b0a31ac1e585b3072e0eac11c84971a0e263c0008077004e3b7c1408ad90006098c55c84531cba3a7c39384c700320184777850501b2034403384210e2e09742c181bd062e20fc0fb831903e223a40dc85e1026e1c2c23585168033009c76f8e9f15ce014420b8e0d1b0a0f2c2d98397075608e424b84531cba1c9c2638ad715c61e7c2ae821d0f6e2ad455980291906341c4c7807705022b6455c80191dbe3a7c57384171c1a36141e585b3072e0eac11c849708a6397439384c715c62b5c3cf8ab3156a320c683800100062b641a9826308b2356c5708ab90aba123c6a186c5097611c40a9837d12960c0405d8521029e1e0c36d819319e90066777850501b2034403384210e2e09742c181bd062e0c6400c82e280d72b9c20b8ad70aba2b8c3cf81f880c32a1c3088edf1d3e36141e585b3072e0eac11c849715ce114c72e8727098e2b5c571879f043a06ac5598ab51906341c0018ad906a6098c22c8d5b15c22ae4247836b07da073c0e68521023211a402c830101e206a423381d90c52043c6b786db03ea1e14679819280a3009c5718ae70502000c56c826315c22b5c3cf86bf02ba08bc10e8c8302f210bc03e84ff00a2028c56d405195ae2b8c3cf855d156a2acc10e87b70052000c56c807d0356027c527845915c22b9c6c28e9f00a2184432c82f3052a39cc290807305063bbc3788061141e01ac043807f101e14044b0887b06ca1154053868280d70c6456d8c6b079616cc1d582391a0e3b7c6ad8ae715c62ae42298e5d15ae105403586970e4e090426385170a0a04dc06c81b901a2019c210871704ba160c04e867680c3293c5708ad70aba2b9c030880f087604a40f740619d3e2b6c18c8c6b079616cc1d582391a0e3b7c5278ae708a62b5c2ae8e5d15c61e7c03581330e4e0e9c26383f3059e01840b8813704ba02640dc858312a20c3a028cd85079616cc1d58239072e2b5c571879f0aba2ad4559821d0f6e00a40018ad90356027c76f835304c611645738ab908a6397474f80511ce63bbc0548087124215f470684970e4e131c28280d901a2019c210871704ba160c0de8d4302a502a618c8adb18d60f2c2d983ab0472341c6ad8ae715c62ae42298ad70aba39743cf806b0e4e131c28280d901a2019c210871704ba160c33b80a915ae326417386c6815304dc0dc809c814f1a940c7409d87b233d410c402995ae0d1c01482e080fb0d4c05d810280332b9c2298e5d00d61c9c26383cb0b660eac11c8ae300c209742c1801907f633d200cc1bd1c1a0fbc00c406195ce2b8c55c806080d70f2c2d983ab04720e5c01283fb19e90186777871715ae075c0e1817101b2060406882e101c9014656b855d0f3e01cc10884bb08e20a541be80bb0601009e5718ae70006009c56c404d95ae2b6c20a8ae10176148405c84ff15162b8c5278263157215743cf848f029e03e41ce804d00da0b2410283d101c619140b8878f05c900a64a58098804f0c241408a4f12fa0d4c1318ae115ae15743cf881707222ad406086bf02ba08bc21a821d085e027c559807d013206040d587b7067e0c0418586ab01760bcc394852100e607ba00fca8b04ae1fe450985490af21124147400d84960452001cae307b600a456c8ae7102e29346ad8ae115c62ae42298e5d1b0a3a7c63583cb15ae009c46188bd1182003403881730b3e13b44228047096614542998e0d1906223c56d8cf50e1613144b08909120e105402882211ce60eac1cb80b90472007c393800315ce2b8c55a8817149a2b5c3cf897d0d5228ac05386d700c206dc0ef40618b7617f41b6830b00d61d6a001cedf0702131c23485e91a8608f414e808d11560b4c0de851700060542006cae7004e230445e8ba111862b8c0148ad9149a356c5708ab908a62b5c2ae8e5d1b0a3a7c3cf8c6b07960a0435f835f049a0c2433085fb1dbe2b6c67a86c31906084c20a8051039e18fc290800d07560e5c27f8d430d56004411e8239003e1964188834303aa0ef403088ef025a048c263841b000639cc0a8406b8eee168a013cae300522b645738817149a356c5708ab908a639746c28e9f18d60f2c56b806b1dbe009c0b9859f09da211402384b30a2a320c1d8888f15b633d43858e73098a0e04328841500a2065c1d58397017211a411c801f09fe17a411e87271a86196414e84c7011a172416981d501ce182428b8596804f2b640148ae315c22b9c5268ad7004e167405b835f0f2602a440b8a4d15722b5c2ae879f04de0ee40bd824d0cc201d42fd813915b6084c3288415032e02741f284c5039e13fc00b850f022902a60a28ada804f02a456c802915c62b8455c81430cb6009c2a986f906be1714361865115b5009e013865115b5050e5708ad90052))) (q (ReplayFast.packedGroup 6 0x2ae4574400195b62b9c0008ad700122b8c00f859f0b3a0d7c20a802715c62b5c00f859f0b3a0d7c000800915b202dc1218a4d05d20cd40228ae707b60884262881703920a1c54f845d13da0d42013c245030d007e56b800915c617943dd400995c600040048ad907b61042004c00907b62b8a004c35d15ce2b64570800105d2118413680090a2a0ae42628221017218b2004c4610c7e09b4137835d102e293c17482eb090218b4347834b0c7202e4077828101ed000656b800115c600242cf879f0605006600980b9032d002656d8ae3003e02dc013800115b20d4c5738009003205ec1ed819680332b9c56b8ae300020ecc0ae8ad9004e0d4c131801f016e002400c835f03ee091c1ed8028804f2b8c00f879115ae00fc4aa894b15c62b9c0008ab5149a002456c8213003e02dc00c83b306be2a7c3778ab90f3e12b4017826f04d2288c013817b0cc619241c682950b8603b40a48288805f084c56b83e50e6e00ba013c33f102e0d7c140815d03ee091c4708355004d00fe5718ae70002002400c801f15b20f6c40b8a4d016e2b5c1d9835f153e1bbc2ae879f007e205c5268415153e1bbc56b855d0f3e05ec12686630caa19241c681970b8604e426283d7001a0e9c0da8310807f0a040ae83b9005e07dc5a48247004e1314306849111ce1cd2013c415004e0c9a017c817149a0d7c54f8ad70aba0a040ae83b903ee091c01484c5062a12443b088e7097500a620a8321004f065c1bc81330c8e052c2318528803f2b8c0008ad70bca1eea00ccad7076611941dc825880132b5c3cf8a4f0f761994181858b0d7a2ad42cf800315ae0ecc2cf835f0aba11941958281003d000e56b83b306be2a7c377855d0f3e07942e1836b07ae045c0ab876b051e04d40fb80d502720e9c308836311dd000657183db15b2000c0048ae115c600042768ad70b3e098c2ae879f15b610543288019002208f4155806c8013000c56c8e7306a63614000826315ae009c004833f06021aac17b82f300522b8c2768ad70b3e098c573879f12fa2a2c56d85f5007e00bc040804d0eb100be20a8ad7151617d4131855d051e05c42a4829913661d0406383d080532b6c1e5805315c613b470681ff0b660eac11c849715ce114c72e87271d3e3b7c2638c8304c611646ad8ae115720a7c017858304ba0e242fb8e7d09ae350c2a7869d008500265738ae315722b840018ad91ce6320c1a9800109da383456b859f02e6098c22c855d1b0a1e7c23385e100a22b6c67a870b011e230c5d0824f082a11ac01486ab017201ac19884ff1a3634740e381050a5e19640e582550136042c1008223091a03cc1238009056201b2028cae715ae157457180010b3e1784047802915b6105467a802719062b642768e0d02e6000c22c8d8500a20bd414a8e7309fe04cc0358593002d01465738ad70aba2b8c000859f0bc2023c01484ed15b6105400182630e1611ac67a8c8315b20d4c706817308b22b846c28221017213fc32c8131099a39cc035404388820072017c3cb0b660eac11c81bd07f633d2014ca8b0d52137c4d782da804f2b8c000804715ad000657183db15ae000c56c835304c62b8c01380b7060200040bd8ae115ce0ab4370829500b203d4014819715b500a637b824d13222b5c2ae879f149e0c24330807502722b6c20a8029051e005c29a836b048e048c35183a302e20f8c0be849d04f6099a014c24b01421aea013cae315ce2b840018ad9000212b40138adb0dee26440bd835304c62b5c2ae879f0ca210540cb806100be1aac05c8377047a0d0c051865900d211c45d088ef05f203345268122804f2b5c5718001095a1bdc4c8817b15b2000c1318ae10aba2b9c3cf8a4f0612198456d8415004e230c355871d068604ec1bb823d08ce02643518659062227fc363402795c6000456b86f70f3e08740d584ad02f6000c56c835304c62b84013872908d200a402c8301051900a656b8ae300021bdc3cf8c8319ea2b6c184821d035612b4126817b00062b641a9826308b22b9c2ae8d850e5211a47398059060200bc04c84f10a7e3834035402785e60ddc0374001895a000200cc38104261a6a000cae715c2000c56c805100020a0401380190052018456d402995ce2b5c2ae800315b20d4c1318ae3016e0c0403982ad082e3834739898f008618440148627048e04740f88adb02fa000c56c82631906383422c8d850c8e0a5401c846b020a33d403540298632320c0018ad91ce611646c28d430051010e57180b7149e2b5c2ae8ae70f3e0c6c491891f156a2acc3c8815900860a4a00cc05115c2000c56c80010032018456d4073924208b2035cedf1d3e2b9c2298e5d0796014c0ff85b3075608e424b8727098e341c6ad8ae115c62ae4035406187020382028cae315ae12a402840539a86014a00ccae715c62ae400180511ce6105c70680271dbe11646ad84531cba361474f8c6b07962b5c2d983ab072e08e424b8727098e0064040807b010a106c3048d430a9e320c34e804b037a1c342c1844104ba135c21b40198032154c0138edf1d3e2b9c02884171c1a36141e585b3072e0eac11c849708a639745718ab900062b647398727098e263c03b828108b2356c56b855d0f3e01843848d431ae2153c34e81bd0b06097456d831703ee105412388e9075a02640eb817080c3320c56b8ae700c2) (q (ReplayFast.packedGroup 6 0x734099803e802731ac00082650732010456d803706e214f42d983cb1b0a2b5c571879f06060e5c55e8ae715c20d247068d0703fa08e424b8d5b051e05c40248edf1d3e2ae41a38a1d0aba114c72e840b0cb204fc23e84791a86012c10e81ab15b2320c00d83530d5610640a9822104020cc438581bd0172091c1e7829d19ea0074096802b06220b342c48065098e1cc4088823b00c209d4268825d1dde17dc38b81750025012e1d482a501550126000839900822b6c01b837115c62ae456b879f1432288450e855d15ce0154545830904ae12a41a08ae100921d64291848f02d21bac1ea404986ea0004205826515ce2b5c0b88409101e17d416880478b0e0bdc1c7806c808b196c0008a4f15ce12dc3518117021a05843c781ae80630004132871d0e5205a4018404195c6000401b8abd0e9a2b6201fcae70c220a0c1d386f1091e049201bc07915d100a655e8ae2803f2a4c0c8401b894a10b41ad4013884616a401b400795c60f7c0038013157a2b8a009c3dd15b1001e56c8ae3000e2ae4574400795c6003c52a801300522b8c0078a550026007c17b82e915ce205c2ae80070f760674332856f0bca0ecc54f81c10b720d7c22e811706a20a3c04740078036004c571801f05d22b9c1c882f7008e1e7c18484a9043a1edc5598a8b0aba2ad419e800715b6010452a8471082a26cc209854904de248c3a280bd053614dc07d401b95c6003c6838013157a0ba45738ab91a86121c56d8edf1ab6114c72e8e7316aa3a7c0038e0d1b0a320c27581fd01a6153c393803f098e160c12e83890bee39f400d868519e900a657087bb033a15bc57086650f761bbc17b8ae7156a205c22282ff0b8e2a7c368857506be0d4422e875f12c22acc1b2401b9ab638842a7820d0b62006a00fc5d9000e2b6c571800f002638346838c6d008a1cfc57187bb190629540ce8d8516aa0bdc1748ae71ce6397455c8817153e114c02483f71d3e013476f8d07005216cc710842b1a8608e4069805d0e4e06f4263858304ba08ac2fb8e7d003d011663685d900262d541748ae71ce639740228e731c1a2b8c0a08d85001e31b42d98d0703fa08e424b8ae708a61c9c55c8d5b0bb22b6c55e8e9f190601cc39f803f041a160c12e82491c1a38842d8800715c62af474f839315b636146a1804b00d639f42fb819901b2028403384210306096c267809d19e901160248e9f1dbe383457181411b0a003c2d981fd0472125c2298727098e2ae46ad80071a86153c01f858304ba0e242fb8e7d008901364be808880932af4571404787222a2c571800f14aa1bdc37c878f0f261afc1dc80470a2a065407585bd065901167108d07003e320a003cae302c62b64573801305ee2b8c007800715c21eec3778a550b8e0e645108581015e01fc33e8575094e1994189400795c6001c55c8ae8800f2b64135801305ee2b6c205804115c62954059833d16aa0bd417980af053608cc57384c506ae2ae455a8817000e295405980af00262d5411984c515b6102c020833d05362b9c40b816914420ad413886930545001e1b88113046e2acc50e8a210186159415a8a93116622bc1388af50a42001c1548062807b108c01bc4330145008e72e81bf0ef611cc34281a3047238340de858304ba388410c804d02ca070c01b83070846350c050819f004500de77785a901ae02840338433084a3bfc78081a714020f8c186825a8047019c2678052803f33d456d8d430045006e03580370782136a009c01b067a004c13186e715b1006e55e8ae28027004c00d839915c22b8c0078ad9015e1eec2c586ef0a3a088457384c5031a020c1a8401b80262b84571800f0dde1eec2c5884101261e845738a5715c219943dd86ef0da22adc03b401381360cf400982630dce2b62009c09b014e03345748e2115c6003c19e8e9f028238346838d8515b2320c05784eb004e0e645598ab5008a0c8c1108333015218fc1e9826d04d213141ab8ae71ce63bbc00982b908a6143c28a8adb0082105467a868500362b9c0bd8281102e15945718a4f12fa0e4436680c30d7e057437883e70aaa00f40278049030a07cc10780df01c5006e361862d022612246a18e5d079e169400f82390035033655c8ae2815318fc1e9838303a5029e053809b095616d456c40a7869a2ba2051c06701430e6406840238d0a01742d8802281372af4571402389ae01ac011809a813b38847068ae3001e341c6c2806f042d026e0a384f2811f04d447b408d949e05cc16e8034804b091c2a4401b9dbe0094393801a81072b9c54f881714aa223c18285d70a2a04f42b9835f08b901fe2628965046501f63778a570cca2a7c40b84450da20b1c130844d0ebe1d94182876b08ea25844b5890913e61154206832e800b2b640b88273000a146c21440778416129a028c0bd0d7500de26b814700a1006e2638edf006e006a037cd0700de0dfa039cc83073633d2037c04b0dbd01ae26b811f00c9018633886130299005667a801480bf2ba4573898d0cda020a001c665149e2b9c55a856f0f76067400181c080b3153c10640538776087a01fc239007d01460d884d705de1c32026ce5d036239f411f4043867216a201fc1d504f2036a017c1c50995002e00580298b6611ca013c36108e5007e281845e80132b8c3da879b0439000656f8001157a2b8a000cae30002) (ReplayFast.packedGroup 6 0x2b9c009801915c6030476f801b1d3e114c56b80b7000209ac56c8e731cba31ac683800b0b66167415d81fd1b0a08e41188727098e356c5708371080a295c641859f15721e7c1f5855d102e0c8435583e5008204fc32c8357067600340a9828f08f2190c47788bd048e2b6c67a80430d7e01a41e78085018a106c433802280332b8c00e84c5002600041b88a4d15ae00242ce859f04d60d7c02d879f002e157405b8ae7102e223c1dc8649049a2b8400c83e50cb2049c006817115b60c7c0b383be803b00041b8801b15b22b5c00480b704d62b9c19083250d420bcc17a85db048e0a440fb834f02d9006656c865115b5005e57183df001202dc00d800109560782004cae3001201e4574400995ae1e7c000801b04d63a7c5738013102e31ac1e584ab004a3974229855d0012341c2d98a570016361400c837b06062b846ad83ab091e08e41188ad9157228846418adb19ea102c1fd81d5025a0c1c6a18e73003a160c0d8825d1cfa09242fb8199002e3b7c0b2803d083e096c267803105ee05a417982f50bb60ffc349846902b6091c1e38173058607dc35f888f112a0874262828b03560c04706803b0c4e13c4010403180360064004802515ae1e7c00084ab04d60dec1818ae100262b9c56c8ab91ce6397474f8453002e3b7c56d8c831b0a33d41fd8d5b1a8600740d88e7d0bee0f2c2d983ab047207542c1825d060e341c0058231025a09240cc8165007a107c12d84cf0aba19641d486ab042203f423884bb06862e8416282f90afa383200bcadb00262b5c3cf80250aba00240008a21006e2b9c55a8ad9003612ac135801906f60c0c5708a57151600c417b8169002e176c349828f0b9e0a5432d859b12aa0b0c0284031804a2a2c5738ad900322b5c3cf8001003612ac135837b06062b842ae83a90d560844071847106862e8417d82f8803300940048d8518d6341c00585b315ae157457384531cba000400d84ab0f3e09ac74f8013079600c45708d5b075608e456c8ab9144208c46418adb19ea0fec0ea812d06e200dc00c8edf098e010c0408085083600fc17b81691ce6176c12382410a7213344a88022807f2b9c012800900622b840098ad915ae1e7c2ae8001144200dc00c8edf00862494042808106e22b6c00d84ab04d6196435583e1002e0d0c1ca88bd063e031c363886704120f4437b803e80872b9c2298c6b1a0e002c1e585b30756004c6c282390462397456d8c8319ea0fec0ea812d00363a7c263800115720dc46ad8ae11dde12ac1358ad7068e141402280870b2601040b48e730bb6160c120825d0a2e1c5c10c80430079011657384531a0e002c1e585b30756004c6c282390462397456d8c8319ea0fec0ea812d00363a7c26383470a0a00041b88ae10956388456b83491c1a16c4045806104ba1c5c01e85a90bee39cc73e40418cb600041b88ae714ae2b5c2ae84ab0f3e205c32c85990d8a263c37586bf078a1a0a00cc01315ae1e7c012855d00622b840008a21006e2b9c56c8ab906e22b6c52b801b095609ac40b8a8b12fa0ed41478041002e0bdc355834300320e52020ca8b15ce2b5c02a800106e2102c2ae801b095609ac40b828f05960dd40238016806f0acc573403195ae1e7c18140198cb223bc17d89a7133a1b1c2c386ea80130024000805715b5002656d8013000209ac2558a4d06e22b5c02d855d0f3e2b9c40b81670bb6091c0fb800900362b64109800104d60dc42558ad702ce176c0098a4d00b62b9c40b851f14421ce400c400995c22a7c1fe86ef156a1d9c03888450dc6223c4b08009143a2acc0aa8494804b000400d874d15b1006e55e8ae2802f00042558ad70c8623cc355824702d2176a009cae300262b6c1cc8037000209945738ad7157a005c05b82bd055a16742cf82f705e60bd456c803106a605ec1c383010c5e1cc40588626802f2af40008ad70026155c042817d00f6020456d840b073200dc1328ae700360d445708ad906e2009417b82f302d200c42ed81cd025e04cc120801701ba057a012c037000200941b88abd04ca004c00d8ad906a62b9c03d808501020d44570892515ae1e7c2ab83990d56106432c83950c86078c06388bd0d8e0f4443382090dee00fe1b38202804b2af4000826515b6004c00d8ad906a62b9c4928ad70aae0e6401b80551516182c05c80bb070a00fc17b82f30e620094112403f8002099456d801300362b6455e8ad70aae2b9c492803706a60e64545860b017202ec1c2807b010a02041a88ae1156a2acc50c8a1d0f3e1aac0f18395048e0db4015875304a2161c37586c680372af401b80010e9a2b62009cae3006e004c0008a1915ae1574132879f007e2b641a9801b15ae02dc3c8830102b1006e01b8adb0026006c01f8ad906a62b5c3cf8001143215741cc826501320c0c048833f06022b8435580b901760bcc29081e70cce1aec052846e807f00dc56d83f50001006e55e8ae28027000450c8a1d15b60e6401b826515ae0dc429e8ae30f3e004c00d82f305ea1004022875280372b9c2e3800106e20e6456b86590d8a1e3c1d482a50b55004e000826507322b6c01b8ae3157a288450e8ad702e2004c15682f705e62b640d2834f0061004e5738041051e05c4024800104ca0e6456d803706e22b8c55e8ad70f3e28741818ae100260bdc17981690bb6091c12f8ad90062)))) (q (q (ReplayFast.packedGroup 5 0x1c450889f00660bc422a8215003d00360038021106a2b9c2d68ae300022acc52a80030052205c0128ab50062003c450889f006616d42ad8085000e105c571800b000602bc0b482f505e600bc01a8455080e1edc006851b0d721b5408d818b09c604cc2b38519011a056a006c3710c2200bc17981690006003414a8521079200dc24c81e903da0c54218400f800e20d45738025000216b41478a55000616542b284b30a3600340078295005e1c540bd81cd006a18bc01b85670359003e40b80070006003c13e83f907ce006c32c834b007218ba018c00714aa000c00b80ce804b0004571800715c21eec03e40218baa2b8a00ecae300161eec367400195c600043b74019807606c2000cae3000e007456d8ab3001620d401482e900063a7c6c284471a0e38841f48edf00622b9c7398ab515b2320c057837309d60e6400c864100420ccc0008eef098a0d5c3278d5b07560e5c2b28cf5047213bc293889f0d0a094c0128d4300b10076571801d15c21bbc3dd80290956000c003883515b2190457384c50aca0b1c0034021800e00840008ae080330ba4240836b00322b8456c800195c61eec52a8001015e120417480290dde02fc17e8ae7098a01044c9836b0211010600c85d10a82151c067403f95ce248c54a847e8077002c03780028057001c1a4803a802700ac009403d82de001a01dc00706d22ba201cc097000d00de14185d2801b09fc00640358872001a019c2c1000d00c608980088027004c050402f85ee0682003c0070005004e00980668057004c06c4025802603a2011c01307110086009812a803b004c04a401b802603b200cc0130a5d005e1d0807e80230044573401395722b8a008ce7308a6122a007c4c512ca0a9a006c16b016a00d2005c003001e2b8a004cadf0007017c56b8009016e006c000826b15b20e64005837b07d6005c5738ae30b3a167c00c840506be03040018ae10926003417982f515b61d4c296802b076e10743498247052a07dc01c84a90d7e01d409c80c90435003657183990016002455c80190026005c57380c100062b842478001080a295c56b879f06f6157405b801b04d6205c19083e50dd60abc32c84c5001a1b141478adb11de091c2ed83110a5a0ef4008401980020e64005805715b5002e02f800b15ce2b8c56b80090002006c1358371016e005c2ae8817098a0c84370830115b605a42ed824703ee23dc25489010695002e0048ad715c6167c2ce835f15ce0064009800104d610141b88a5715b2205c0058adb02d2176c123824103ee12a435f817b0cc201d414a89e102720b0c01c803311221aec0c4813d005d002e6a180170012) (q (ReplayFast.packedGroup 4 0x2bc00b88350b5a0a3c5718417156a205c73984531d3e2acc52a80250a36145407a86bf020e005412e8583006210fc0d9889d0ff6020c251800512c227cc1b28ae300161edc0018ad901ea041c55a802c802b000c573800700162b6401080af004a146c07a80ff15c604042418107082e145435f8ab5106a16b45598a55002a003400383e90906002c5738c8309d60dcc00f802900062b640578edf1ce600042298e9f1cba36142238e2103660e5c2778727098e05d400984210e2e3bbc1b5822115b600bc0fa861100690056065847502e200144b089f306ca1d2c3db802d000e0004006800b15ce20d42d68021003e00a40018ad9015e005c64184eb06e617641f48edf1ce6114c74f8e5d1b0a111c6838e211ab60e5c2778727098e008c0ba80110026135c21087171dde0dac0158d4318da0052018c00b190613ac0008e5d1b0a356c0fe8239068a0752016c6650b0a2a7c056875d15b6027c2b980f1057607740f5838a804b00a40018ae7000e2b6405788350b5a000452a859510b2214c110802f007900865738007106a2b8c2e38024803f1dbc571400d95b2003456d4017800e20d42d68a55000635bc6b882070f02040409080cf005900360058ae3001a2b9c0038835156629540018ab50b36003c00b85648037002c68383cc801f) (ReplayFast.packedGroup 3 0xcf420a8241073e0c941b785e8800b00840058ae7000e320c27583730052000c56c80af0bb22b8c00683e91dbe205c739800108a63a7c72e8d85088e388400b8005098a07ec11a8d5b072e00c427785830e4e097426380230022350c00a854f0f3e1a746368adb19ea006200ac0011cba001c223801f00523a7c0068e7315ce114c010800300162b640578017102e001426281fb046a00c42c1825d15c60fa476f8e211b0a320c2758373072e13bc39384c70046004426b8d5b082e0bb435f855b156a2acc41a8305006616b46a184bb0a9e1a742d8852710b2214c327803d005e1962002c0210052000c573800715b2))) (q (ReplayFast.packedGroup 2 0x6571800d000e0fa476f80291d3e000472e8e7315ce114c1d28d850016320c27580050b26341c0138a550036068c11c82310e4e131c56c800302fe008405788350b362acc55a800f0aca13142ca851b01ea0a1407f8101049a205c2db862f02f216b4040834715b607542c1825d02ea004c21087171dde) (q (ReplayFast.packedGroup 1 0x2b7c1cc8ae715c6001c559800b106a29546c28817156a320c27580050102021c2c9824d0b36003c00d85650b6e25843178281000206e400e8573007d) (ReplayFast.packedGroup 0 0x2b8c3b78001001200a41ee8ad88003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000208000000094004000000000000020084020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000208000000094004000000000000020084020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000208000000094004000000000000020084020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 91, 101, 158, 170, 172, 175, 207, 213, 231, 235, 251] 0x800088000208000000094004000000000000020084020000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
