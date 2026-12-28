import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x20220438861) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21dc39867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc78881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c668cb)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227448821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x6a054)) (.fork (leaf 0x17a2b44682d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11d80a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x17a2844e81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722d4598a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43b869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb956b236)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c32829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x13225c4a889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1662ac51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422744d88d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e88c)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1422744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b635469893)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee35c5b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xea1942a845)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e478881)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2744d88b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11b806)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544a855)) (.fork (leaf 0x15a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda19416825)) (.fork (leaf 0x1e22c457891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x102145) (leaf 0x110a1f)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea39471865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1bc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17a2744681d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3446684d)) (.fork (leaf 0xf61d439853) (leaf 0x128820))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1101a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ba354668c5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a895) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x87)) (.fork (leaf 0x17a2c45688d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c456891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15e2b45582b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb355f2bc)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc35867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x1a625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2744d895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc3d802fe)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17a2844e895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae35469853)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2444788b) (leaf 0x132834))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20230440841)) (.fork (leaf 0x16e2d459833) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc558a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235462855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10d1fb)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac678cb)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43282d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x14224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c66891)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbf57723a)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1a433827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a2544681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba35469855)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1da374688cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x85)) (.fork (leaf 0x1622b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x202384688a1)) (.fork (leaf 0x1762744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a433829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1722644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744d81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc357f23c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x18628c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba1540e815)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10f1c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be35c69897)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x19e31c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x106a0b) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c470881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10615f) (leaf 0xb8569236)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [35, 39, 99, 103] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d638c6586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea35462855)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3ac728e3)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23646b859)) (.fork (leaf 0x1a228448889) (leaf 0x134838))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10614b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc157b2f4)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xee19c23827) (leaf 0x121812))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35469855)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3346284d)) (.fork (leaf 0xee1cc29833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15229c52889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x20238440861)) (.fork (leaf 0x1722d452895) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5602c)) (.fork (leaf 0x15a2944682d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbd5732e4)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434865) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c698c7)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x107147) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb4561234)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b23544c859)) (.fork (leaf 0x16626c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e234466891)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ca31452865)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc4d82302)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744a88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ae35469893)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb5d64234)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235462895)) (.fork (leaf 0x15626c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da3ac668cb)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1da2f45682d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d88a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xee1a433847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba35469895)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c434831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e4748d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63ac5d8ab)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b62744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb9d6c236)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c4688b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234467851)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45788f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xc2d7e23c)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19a32c6284d)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x112a23)) (.fork (leaf 0x10f1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x10e1c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c27847)) (.fork (leaf 0x16a2cc51833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb7d68236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3544a855)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc48831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x16228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x640a813024043084)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc0d7a2f2)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1bc33827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa34c62855)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xea1cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1111a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da394668c5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11218f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c828))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbcd722e2)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a31461845)) (.fork (leaf 0xf21a432849) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b448831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x105147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11a804)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d63346588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235464859)) (.fork (leaf 0x13625c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c234466891)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc4581300)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2844e895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d636c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19426845)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f478881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2744d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb6d66234)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3646a855)) (.fork (leaf 0x13a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c457831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x16224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e440879)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233c66851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea394718c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbfd782ee)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea354698c5)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3446684d)) (.fork (leaf 0xee1d439833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744a815) (leaf 0x13683c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2ec5b8b3)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7)) (.fork (leaf 0x1622b45282d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62744d88b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xbbd702de)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c456831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc2782f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2744d895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc357f2fc)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1422744681d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69853)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021c437869) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43b875) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb8d6a236)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4568a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c64859)) (.fork (leaf 0x1a22c448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1422744d895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11e80c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623c45883) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19a3144684d)) (.fork (leaf 0xe618c29833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844e891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5702e)) (.fork (leaf 0x1da2b45282d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10f1e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb4d62234)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2dc59897) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2022043c841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x19222424809)) (.fork (leaf 0x15e29c4782f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d81d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22945d088a286b725c457741c99ebe07247b04359825e04c4372434f91c6295c453433f8ba6187a19ac203047d0cb64d0832c83b7076c56f4101820204d40dc433391c2238c577416782060c240dc816711450cbe2028b49080d0cb64d789b715c20cf41c8432b82ce06e218ec7e706390b5616a8ae0865321b451c431b95ba1f9c360831a864b1294571432390d20c7e41b88a4863b26842ec861e86372b7429c8a510dcd0c6616882cb03310c560dc830910a22362039c401081201cc21781b686272b7c0ae847d03f50b2616d82c88623057420f430f837e19ec35e8672849309245a08242861b075456f430b8f5a0c2647288df03710c1e2708209032208fa182c53711ca22a2180c4c709410b3e4b082ce85ff0eac1c882f9868e0d240cc42d5857e24d4167c96503710b2616a8198858f131c264878e858b046408d81b685872a0c25442c19202240c0d342bf95c224c40b38934857b0d141a1819885733e047c84217842e373a15bc2171b990ad610b8dca8567085c6e442a9842e371a07cc0f919cd0a9e07c8ce4853f03e4671429181f23382147c0f919bd07c60f88cd8851b07c466b428b83e23352143c1f119a50a160f88cd083eb07d465d428383ea32e2140c1f5196d09fe0fa8cb484ef07d46594275801632aa139c20f18a909be1078c5284c7083c628423d841e313a11cc1f7186507f60fe8c22846707f461041ff83fe3052108c1ff182507ce602821103e62fda117c21117e508ae56c869684532b642ac421f95ae0ada028cad300a108761d18390843706f42c689090b0108660878ada842f370c0008dc4842b32f43438cbe84031e5c3cc879b0f3a06e447d88fd15dd07ee0e88ade83f330ac2cb8c2c83eb32bc0df8cb083e33334667815f82be2b7a0eeccbd165632fa0e7cce919d607360c68ade81f3336c0e18cdc8157326c64c8b2518dd002e0058c951909002e10a80ab041e315c1068c49040230e40fe8c2901f2073c0ee81f103ea07340058f8f1f1a2ee2005c00b178d07360e68bd483eb07e45ef41f183ea2fb20eec1f117f9073e0e78c0c81f307ec60d40ab841e08340fb81fd03fe31ac6368c5918b631546228c47187630d46118c1501f207cc0ee8bf517ee2fc45f280ab17c503e66028bff01f22b6a10ac20f041a07dc63f8c8118de084c6338c55188e30cc6158b0f1859084e6378c591636316a108c21117c206ec5f1421183ba2f92107cc4b03823132106c1f7040230da0fbc20d041e07dc0f981dd180e30246008bf517ee2fc45f280a917c5083e0ff8c16841b07f46124201840207fc0fd8c18840307f461341ff981e000c60841fd983a06f460f41fb839e07dc60541cf83e2073c5fd41f183ea07c45f541f583f207d45ee41f983f207ec7c68f8b176d07ee0058bc483f307345e941f7839e07cc5fc41cf83e2073c5f441f183ea07c45ed41f583ea07dc7c58f89176907de0058bc283eb07345e841f3839e07745f341cf83e2073c5ec41f183e207cc7c48f87176507ce0058bc083e307345e741dd839e2f5c0ee81f11f0a3e0c5d741f180162ef20eec1cd1795073e0e781dd1f0e3e145d841dd80162efa0e7cbcd039b2b5c5e4400b95a62eea004c00916d6002a0e5c00916d2002a0e4c00916ce002a0e3c00916ca002a0e2c00916ba002a003c009168a002a002c00515fe001a0e1c00515fa001a0e0c00515f6001a001c00515f2001a000c00115ee000a0dfc00115ea000a0dec00115e6000a0ddc00115e2000a0dccad915aa2baa0dbcad715a62ba20d3cad515b22b9a0cccad315ae2b920cbc00b15a200220cac00b159a00220c1c00b159600220c0c00b158600220bdcabb001505ae549800a82d3218c003416790c2001a0b2c85f000d058e416800282c320ac00141519052000a0a7c82500050516411800282872084001413f9036002a09ec819001504ee356800682731aac00341378d52001a09ac6a7000d04ce352800682631a7c003412f8d3a001a095c66f0005045e3368002821319ac00141078cce000a082c5c3000d040e2e08006820316fc00340ff8b7a001a07dc5b9000d03de2db800681eb16cc00340f18ade001a077c56d000d03b62b5800681d315a400340e78ace001a06fc565000d031e2b18006817b158400340bb8abe001a058c55d000d02be2908002815b147c00140ab8a3a000a054c51b0005029e00385190009029600385170009028e00385130009028600385110009027e003850f00090266001850d0001025e00185090001025600185070001024e00185050001024600185030001023e279800881170b0c002408785820012041c2bf00090206148800080ff0a3c000407d8516000203cc287001101de142800880eb09fc004407382d20012038c167000901be0b2800480db058c002406782c20012031c13f0001016609e800080af04ec00040418162001201fc0af000900f60568004807702ac00240378152001201ac081000100ce03f8000806301f4000402f80ee0012016c075000900ae0378004805300b4000402780560002012c0290001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa4627e8df6851713e47024287850e0a2c2778de6851713f46fa428789f2380a10bc217050e146c6d9428789fe370213fc2b704fe146c6d8427f89fe36fa11ec2b5047a146c6d7423d89fe36f2119c2b30466146c6d6423389fe36ea117c22f053e07fc662828a845f073c678421184220a44143827f198508460e78cee83f308f426881f904660844117850087f31e5c3cd879d0f3206e424f84a68287050c1fc41bd837a161c2c043dd94a20ca21e3c3dd078e2b6a1eec97f072905060df83dd028e0502042c1bd0166027404243d595c612dc1ea444588621112149c00105360f6c149456d80be2b7a2b5c1bf030a05640a044378ba210da10dc5eb0e92086a2b4c62116f6189a2b3c241166e0912255c76d16fa1daa0b6c1c30862054c0ef814b02d9129657184ab16821292087c10f004d12a62548ae289431284571456589562b8a1afc35f15c1158e000882e89e3001443341cb839613c22b0c1c10b89157e49b8ae08abb24cc570422b82be08aa2acc0010525155e49a8ae0838b07144eb4555837e05021b0c36115c10d8e1b18ae086cf0d9c570436586ca2b822a9c1c30d5d15460dd803883af075c56f4495838e12520e9c1d315bd06d60da8adc835f06bc56e407b800601ea0d8c1b115b906ce0d98adc8a9f06fc3394289800e0a222a6c6e515b9152e3768adc8a7f1b9c56e44fb83962ad2004c009157d04360868ada8217042c56d44a389462b8a140c1bd0b01098e00484fa809f013c29f8adc83ff0a041318ca30156329456d8c85191231cc0ff8c5901a6316a131c26319091526136824a85cb3a140898e86835b06b456e42df85be0b940cc4547819e032c0cc45438fc6165431143b18762266c1c9454195ba11c4099873b059d0f8e1f181988223044456d453b947a2e8c51a45018a02300a131c263191912e625c8f548a5712e47a941f983f230ba268c4d1187d149e2c985258f361da2198ce33066238d2291cd6d0f3e35ba290c7990cfe1db228fce8512ce3a1a28ec005036d146e6d482131b4d14666bd8d6d168635ba28bce3311ce38d228ac38f16320e62289c15d084d01ae0358ada8a23292c247450f91b2215c212450d8612129c0dc450b81a2138c12541d983b22b7a284c15915bd141e1ca8b4f071d14164b1895f15dd140e482830186022b8a13cc2a3096e100213ac48102ea1152137c531114908e635e86c3034d084e13c8ada841f082c1048198841b0dcc4b38ae083ef1b4436981a683eb0f7c22d840083e306ec29241dd90da292445640f98eda2e2c3b440f38cfa1d92005c1dd0a0603e40f881fd199607d41378239001607dc106820f195632b410980f318b6326c2f78c2c81e730cc623827518b2326461d80f315b509d662a8c4318a631a463d8c85192108e611c8c6304ea02ac63b426f84ea02ac1378c7b1926002c6564503839e33d20eecd091a0e140c67b81dd19f1140e0fe8cc7051a0a9c141c1cf19e507f6141850304c6324c0fe826f18f9140e6548263191a3212131c1fd18f231dc10981ff83e6317a0fec1f3047231920f9c2630a0614140fe81ff0a0207ca282c1f91861140e2688c408a032b6c5ff806b180113fe6da80071b6d13f66f780051be113e66fe88711bfd13de56d8ebb078e3af227acf2714a63ca225ccae31ea212e47a744f39ee2072c7b942739ef200247bd426f847231a413984d1041a311211cc26f09e607e411c44f389a2310a277cde110ae378a275c6850ec913760a981df03b1134e56f81e300b60c32268cc3b0b5e30f2267cc991936132e330865b03710756296861e83a321e44d0852f114901b656f81d100da0752264c53913420d72261c1b9038206da25dc9a10a7221cc45244a7907e22b224fc9ad134e2bba24cc4b90955124e3cd87990611124600082d309211236474848c89230a6c149448f947a2e9451b448d91de06e2245c86d149228ea242c4790f5e0cca23fc92f15c111e63d887b5061111de2538ae288e727644ed81a688e31ba456e446f81a20f041c9444f81722b6a035c06b15bd112e2178431036d111e4988ae0888b052c197443f84e205c4124443d8936126411f443b88522cbc21144398cc6199457744378b16187a21ac7390e6a2bba208c7370e7a2bba1fdc873034d044e4ba896f037100b618488a68053349469d402782262b6a012c027005200b401283fa87fb24e4570438987b20e221fdc11515bd059e4ad8b8312b10516429814512b100be01781670c390fe641881450372168c4a843f795be076c597830c87eb0ccc453435986b22b7208acadb04e204521f9cadd06560d643c843f19e76071c79e43d587be12aa1e9cadb07a309ec08a43cd822a2b6a1e5c1b9107e24e2087cadb1622043a1e1c39316ae0e3a1dfce571cd90eee76481c51d950e2e7ad838a873f2b6c138810e8053009c0148adf005a00941cf43b996b212a21d6c3df09450e7e10c827115b507260e48f64871707247b1437f86fe2b821c4c4b709550e0e56e87e707050e1646088bb114d0e0e360813395ba1ba409986e6805f03fc0174359826e04d4372402f805e06e2195c35915b903f64db89a1072100be1958169114500a656d80fd005e00a40128adf03b62cbc186437f86c62d241b2432b81fe0caa1bec1b9061221a441888a886f73c242198f0a86ef22cc45f88a686bb)) (q (ReplayFast.packedGroup 6 0x1ad657088470d671654223457f8d5e2de42bf46b188fa11522bfc7990afd1abe3cc86830ed51ab652988a68d570a740774165914e059445246a98a7a14e42a8817d15b91a9e3fb87ef048605c456e41358eca04d43b445f78fde17da077c2b10ab103a607780e90c391a967ac8a891ead1a8e0fd80590a0118de184863703711a8618481b9108222b2326c64d115912b626384ac8d3f115c576469d86f63c4a34dcefd1e1d1a6668f81ed1a411a5e2348aec8d2b35b43d38d6e8d27343419c46918f36164c0f94211897a072a0f9c76717121da2055c1f301560842346cd1f0e663482345cd1f03ce3482344cadd036e15bc02481b48d0310b4204442388462d2c213467795ba19fc399854a8ceb2394302467384e2090a327c2390c9d19c66b687ab1add19be5288a3681ff0ff407f84468cdb122456f466b85c60b740cc466993d61d92333c8d5173e235a332c67b034d09663cc82588cc7016c0e946559dee0dec2e08f011e261862329cdd1054a374a308cdd1108e374a216c42d0c2103de4ad80f712a1194642289fe8c9f19d42a746498f2e1922326cb711155077642281dc84b30964128876b0cfe2b72325cadb04e2042a324c79d15dd191e73e8e928c8b3a4c752464384e2062c11f464180ca15d231fc0c507560e4416c82d3041d18f62f982cf12ad18ee18481b910a2236a2f9cb830b4617ca31cc3a7072118de42088a88c6b14fc073854a8c6729145278aee8c6308e451b462f9dde18b67808f128c570f0428a420d841a06da30dcf3109123cca30cc57b09ee0724295828307160a9a308c42b15d9183e128843e8c1b214c41c89d90ac5182e3cd81b88c130b8c16e820e8c0f0e545a883908c0b14dc301ca510c03229c5cc88a88bff163414045fd861206e442081dc8bf7164c49d45f78cfe1d922fac79b0b461e3a2f9c2cf037221444ad45f1847e2cd412240f18a6e229c07884708bdf2b7433f8799095517a652488450bcf229407488ac87972b8416a82cf0b260f2a2f2c2cf037220fc2af427588ba09d22f1cae1108a2a0422345e18a72296c45245df935e14e42eec5950fde187a127c24f04ca09222e7cae103720b3c2c9855e897f2a0c25f8ae0817f02fc06181988013299400443e384060f8a0dacadd035e2ca40da45cd8a5e07c22e5c6bf0d76069a2e4c53103e10fbe1f78ae28b8f124c184857f8d061d9a2bcc7e10d821f72082cae10b261da4082855687c7031413543e187c20f8a2bbc2990ab115d602180c302e615421c4c38915c5052e0a581b28ae70a742ac415782ae15522b8c3ed07d606622b7c1df03c606da247c6c114a2123a28dc4b7095909ae135825102e2092a025cadd0096078c0d845118d8214420c7c045031e1542280c2e705d2066227fc8530ac513f67308e7a89f3398473a44f59c72393a279c2331c4513be7078e2289a313fc27c44cd9ae6361a261cd731b1912e66a48d5c894f35246b1427784ee34ea24fccfd1a2d073e0e78d10867333f468842a9851e15e4746428f851e15dc73b428f851e15d4731428f850e15cc7284287850a146c71d4285846613f47124233850a08cc14382a91bb10a162778e1084670a1411985711b3d0a16142856f1b110a1614285011ae90a1614284f51abd0a1614284f31a950a1613b84d11a7909de13b828f1a4d09de0e782851a25073e13b81cf19fd00e6007800d0376018418c8038866f0ce447688f5066e130a1e7ca8b0d35014e1e780528577133415d41f383e615fa108c1f3191208442538ca084ef07cc13b849f19150fc61f884b88af715ec25c45c59e0e3c622e1cf071e2d17067828f168b7f3b8c77a45bd9dc63bca2ddcea9056916e67418e988b6f3a0474c45b59d063a5a2d9ce811d2d16c672b8e6e8b5b38bc72245ab9c6239122d3ce2f1c8d16967188e468b430a7c70d42179b26085a2cfcd95042d166e6b58d7e8b3335a46bf45879ad636022c2cd431aa9002e0058d328b03002c698457f991209da0f9c57f03e631822bfcc5d18e909ce7b48272854f3d9c139428d9ed23db2141cf671ed907f60fe8d1a845f07f468c400b83fa002c68e41ff845e34020fec57f05060a9c14681ff03fa33222bfc22f1a0915f61178d0284e73dac13941c99eba072225ccf4b097114ae7a3852a87e33c941f8457b9e460fc215bcf21056d13de78f82b6856b3ae415a42b39d6e0aca1ddceb5077613dc76143bb87763b422bcce730aef397c2bace4d0ae738dc28dce2109fb13bc706429f9bbe0a7a148cddd05210a2e6ed828a89f3375c14344ef855213e427e8dd509de379227ec4fd1be513e627c8e00842f369410b427f9b4609fa11ecda1047913fe6ce8232855315c415484ff1b36146c6d544ff89fe36e22b8cd850adf35c4280cd5b09eb351c279cd3909a3348c147cd0f050b073c67d4277993e08420e7c4a7039e0a3c1428cc1193a09da0e7c1cf19d9129e643849f98ba31c20fccbf103f10ae65f781f884e70ae413984f31eed09ce1398f7e85730ae424f84f31ee9127e1398f7c87e30fc479c84f51e5d0fc61f88f42856f0adc79b84f51e590ade1f88f40856b0ad427b8ec6856b0eec76a42b3856613dc76242b387763b4a14fc29f056613bc6f642b389fa37ea14fc4f91c110a46148829f09de37aa14fc4fd1bf10a4627c8e0685170a2c14884ef1bd1) (q (ReplayFast.packedGroup 6 0x9564e589bf15b603441ca422d81a2181a111c46708c62bb20eec20b15c5035e2ca8845150224ea047c67b0ec9010675282b2807f01942a8402d869a0d5c1a8802d007e2b8c271870b16c6128a01fcae311022d04438839101a22b6a016c35506a20d5c1bc803b007e0d340e085db0efe1e042e3803f06a20d3401d837906ae0d542ed877f0f022b8c1058209005a1ba41c880d115b500b60e0877f0e8a0d441a6837506da0d5c1aa89af0b2a0774571808f0f020f6401684c5094900b611182550efe1d1469b8d450b0a01046b68ae3040635642cc81c1069a0de41ab835106aa00fc01d85db0f0200b436a8d411aa235946bd859f1c16168428b89af0b2a077406b8e1f0b5a3b9c104820b011e3a6c7388e490e321a04116828903c22b7a340cd831b1e09fc1488e171c56390472a85b10b6616ec2de868101a22b6a340c3910a023c6c70f85171c162b8c10187451a6e1a9473887191e8a195477786f905663a947498e7d1cd6394c71e8e271c260a2c11e8d8b0d66353469f81fe8b8f00b456e40d787b21824355860701ae083a111c5c70d2e1a02047c03f06a207041a6803b06ea0db41bc835706aa176c3bf87810e8a088c126825307220e542ca8ae30416082437489af03ba0f641c485c7011e2bb22e3c465085610220eec1dd1502171a016c7450fde16542908ae30f0a082410586e900591e161c880d115b500b65288539135e00b23c1ca510a7222923c0cb4115c51dfe1a6835715c61c2c2718b6309451de606b81988eef05940dc477395ba14b41d6473d8cfa153a385cae309c611da2edcae30e7a1dcc47f85db0e162b7a3b9c4e309462d8c23b402780c2009a3b8ca7f09f51a060e586808e17082c271874b0e5a1c2c1f2820f1706256c42b83870ab11d6e2018409029a294c29f44ad840612b239ec99f11fe265c276873d01ae1d2c56f473d91fe1cf21f2c3e507ce0662388c7110ec91d6654484a507b22b8a3a5c75915b51cf6571874b041e1cf41c3838d0e5a2b7a39ec011002a15c439e470b92ae15c4362458d8b1a1c2a3acc05f02291d4e1e0839a8e972b8c2518b6308ed1cf62ac86c510ae256a0f7c1ef03d62bb239cc0c9019a06622f0c8450bc11cb656d8111160e009a395c5bb0b791ca605a817300851b5667c86d50c362b746968d2f0d16342c68a47198e32147c570472795b6044458483cc8e4b3a3c391c6fb1d420eea390cd1f0822348238fcd1f03de348238ecadb00d20e7a312c62316da189238dc13903711c6674283791d0d048e64d8c9902462b6a322ce7d0c8a0aca38bce3311ce38d238ace3316aa38d21fdc87907f50556218815508451c4e2e985890e861c2a0bcc17902fa06622ffc2c10bfd1c465ca87628dc72b7429c87fb0a7d1ace6ac85231ac235da317cadd0a721b8a26ec4f70df218ba12acd9904aa365a213c4dd15bd107e3598ae0810f107c04384268e1f1fbc290470d921624340d3470b921a16a4140429986860a6416580ee8d3f116434f45199afa14646ac8d60848f091c58b823e8d2b03342a846718d2a19c40dc46f5934214e431046879ada1bd46b7414d829a1a1c56e47098df23bba383c7e514b213ea382c47d083d1c0e23e84268e032b8415086fe821b042c58a810c8293051c0a48add0fc21d9237fcae106ce2c341b0405d80ba043a37ec7e30b2a187a372c47d15bd075e56f81d7160e076230cc27b03f50c7629c831c8bcf2b740a681b0806f086401b810a82d3145c71e411f915a179c0b481b8823b047408f8aec875b2b743428a4b0a7d01de57184b7075901d603b8075061917164d589b515dd0ae615c8f030b8a1b9430c46d5842a1b520ffc2151a1a2b7c56e8cf90d1607fc68a8d288cab0ae432a46d9857218622ddc6d90b750eee36c83ba8afb08542be44d18c221342119c2150c2207e41198e288517184414542918c220a422d0c6110b4108be10a822e8c3708540ff41fd842a07f2142c2150c2207e414244f383f2085430884f2851f07e43088215051d0a1e0fc82150c220a1c72741cf83f208540e740ab842a07e40554585801616122bdc2b90af50fc615c83f0856f0ae415b44f7857213da2dfc61b0b7d16f630d85bc85671b6415942b58db23aac15a46fb8c363b7a37cc61b1dc11bde2e885d5034d15564da84fa854b211c1528ae082b7056c2aa4193830a06240cc41918322064c0cc46f58f6e1ecc0dc46f388a63c6a377c73f0ddb1e6c07c455d8aba2e642ab46eb88fa05640fd43379c660cdc71a46b3933e1aca374c2d305b20662373cae1074e0dfa372cf151dee3bf2371c7ef0a7d1b8613680b7048909de0fc821504ee343236fc9bf132d0cc61988e271c16384a34ec2b91e061a742e283f109ee1b5e0e4852b07161b5a36dc86910de069a318ca510c6116064e589bf0785002e10a85810db6342c32986d500151b6e117800a8ca71a2c67b461b9dae0fbc76c4215997a32fc10a814d15b90ae630d8ade83f307e429e82b88c2318443298ae08db33abc4db8eac8daf3dbc13946d583fe07f22f2c5e515c11b4e0bf86cf88f61152244c48908fa28e2366c18b031a28da0a5c1df0295183e05b860e8d97122423e8a3e8d93017c56d46c7874e0e6a06ec0e501ba0d7a362ca890ac91ae656e81a7047219ec31a40438086154235bc67b0a7d0d962cb859506c9) (ReplayFast.packedGroup 6 0x93412548859c6623c471a486587ca1fc2132ce331c6a1c6c13240df81be187a415ccf915ba2b7c686868b10c905a60b4882a9107389c43348739b1e09fa437cd29104d21a651c8bad1469219e71e882a90cb0ce401448639cca39e202ac9af00a9218651d8b93147d217e2dc8e930e560104316485d8052353a42dc0290971001600284ce8daf1c247a286d6847b362c11e46d79e023c4c27b86d690b30354125462d8b821c2431686d880ab0c2402a482f8a6a229a31dc2cf0c7606e41848b9f107e13c20c7c05f016a063a23cc7690ece1fdc4174157840a055a185c4790615215633f84aa80af015c200484d94fe29ec57744f585f20e3a277c4ef09e91d0e0d385310a7d1d063a08743034d212e4b28356821b043456d484995c60cf43e844eb950213aa423cd6d0f3e35ba421c9cb12b117de076861c820b1fbc2fb8105037121060a6853e901f2b7429c8a51026510162048405097e203a3a7c0d10c85162e3a7858a907b2a04311c6850e21037e06f862281e7165454080f2907726dc4cf83908b1716a42c5481d8bb2207227fc83d09fd178e2ca85e2906726bc42288a4901723fc40540558c0214d42864025804a0152279c4f309e920c605d861c905f05340d9482d8bae14bc30f48058f361e642f247f3950215fa355c69505f114ae4df86aa84cb23b40dc4243849a099412144af95c612bc2608564871714ac1c54655895e12cc5764341897e2a0420041f9900a1a0432a40d386821fcc06981f88573201415c469d900a1a7213bc7f301a609da3bfc8050ca91b6640286d889eb0d0427a42338fe6034c3bf82328b630d042d843bf86820efa279c0d30fe613ca147c3410fe6034c3bf828e839f034c0e740ab81a602aa014c7f3005116163f9858480171fcc0058d431aad072640281c8871720141c5482b8682394a414c7f31a81209e3f98d3e904b0d0472a4823935e14f430f45e3935e178a405c88110151e8e07c87a2904301ac3334485881210342b2430b890a0c2c199405580aa154240fcae30aca2cfc251481d95b60f041c7481b826a0b5240cc2bf1001205e1c88815963e0e62080c2bf0201204e1e080d1071d182e3cc860a8073011c01c47a38ed212ac25f87a29023011c3db480f829a1d92406c547071d202e4cf8aa10bb21b7a143caa10bb21f72142c7f30682034c14284f50e2a0a1a36bc80507e21b5a003c00715d9201e25c84c3898608f22bcc73f0af10f8616483e08e2b1c5470f48059eae2a247ac43419c920d0472489051c950d0657083411c9514666b3851890072b6c2258037077a0f1421641018eba150c30f80df020114b6296866490031d94080876882af051c0ab47ff95c223fc4cf85568ff72b8441f847e8fe734d43a28d368fe32b8c25b833d09451fb657184df067a01da3e1cae30f8612823f4c3ab0fd113463848f0083eb0a8c0fa44cd899a13423f5c2a3096e10221cbc39716a60e521c9c3c101720e4a3f4c3c101720e5a3ecc9551756254a2b1c1a70e1a158a3ebc34b071d1ef63de80d398b2316c0698ada8fab1834715447f95c226bc2ca847e8fa312dc1ef8077167e15923e7c3a701720e523e6c87510f6069a3e1cb5f08ed1d263a38749034d1ef60558c848f7714bc43c89a1115515ae2b8856a8a9f1b442a74697836e0a8403946118bae17321ddc23d1aee362a13cc3d904f10aa62928696842b051c200403d86be00f41b341f98efe0eec10a861103f20aa4751423d8efe08f2268c77f09a109fe3bf827e8b3f1dfc2cf42178efe085a142c77f050913ce3bf84f2850f1dfc14347b9896e0f6420443e187c2116c22a47b7819e017c2a844b1896212d437547b5896a072a032c0650d511ece29c8adc8f6326bc29c861e8f5f2b6c034864a8e7b276c39e47ad8a4635ea3d5c3090a1a14dc30047a994a627941f784008f4f347c39d8d208f4b21444b081668e3738cc47a8e348c6b18d438d854a8f47053420047a1814602942f24625800a06e22edc6250c3a176c3fb82448f2b1fdc3b247878cda0c42393c09b0e4d06f62ce81bc8f0b121c18847818cbe14d430e40e195b60f04030855101c208623bfcd990fee365a0fec1fd1a1a34523bccf0908663c2a3bbc5d50b991ca626f870b867a18e237dc0ed03711be615083fe855b0ab42ac4311898e0c42375c1e503c22bb22c5c58b05011b86577879d14f61da236ac9511752254a35bc99110e20e42355c9cb071e034456d46a789ce062c12546a599f20d4456e8d291a561a2c68583388d2f04d40dc435b92d60d6a2cdc0fb0eed161e2cd85871ada35bc6b28b431ab103ee31080fb0c3d16fe10186e08b7b010c56e81bb0aa2069c02786b68b7716ec2df42b5856a16fa145c2b50b7908f611e828a845f08bc69641fd83fa34ba2dfc6f90b7d1a0637c8ef0853f0eec7458ea285230a44308829f1c3918fe1488e188c1b0a4470b43bb87761bea159cea70565035606a87788bff034c56d45db81a62b6a2e3c0d315b5163604b85fe8abb0b7419d86aa81af26bc06b414b82962b720c3c1870dd5144e1ed86aa893f1f8c3534467968218fa1f1c8750c190b6e27183e2831f0b6c0c74463898e144a1b6c05f0e510a661f5829886af157457043518afa127a088cadb01360442016c02d09c62b8a1a6c7430b1900b60168351069a09521aaca5102c9)))) (q (q (ReplayFast.packedGroup 6 0x1ec64b6897315dd1ebe54484a08e87031444c416582ca06da381c9bf02cd1bd60db844b0e051b1e74887228d33165c3f087648cf3239c453462b81f60c220a9cadf0ade06dc0a981d6851301ac468406780ce06da12dc25b0511086e10d8ae2864b21ac3d54201864a23dc100431983320c6401fc193007d188e56f81710de917462be8adf1a1a345448c45bd9a9a359c3d6459d8fde188a1b4c2a306d1164629c8a5b0de113be1d3875289032b6c1e080d10f5d11a64d788b8836306c456e438f878a0ef437542819c1613ba0b0c59102c109a62ce828083d3347c6908adf0d3207a2038c5af0215019e033807103ad08462348210824b2b6c225842d00b609a40928218816b0b8405a43258c9223e4100421b898e0c9205ac0b515c5059622582af085105864d785390c3904264d78539021220dc0b041098ba21f9c2e586f7021214fa0b0c161114904064db8816816b1cfc05a81010fce17640c586c1133e0f7c24084e104ea1154529845b10ee0592080cadb00d202d41ef848109be1b041e080b904ea1f8438e812103161154529845b133621dc07881370c9616bc10d838f06960cf41e5875716fa20dc41f85bd02020be43af81bf0e850e3e1ef84df04ea120422a845b0d82294c4cd87e110ee03c456d812101720f04363899b11fe0e3a1d8c67706190e3e1e5875716fa20fc1d840e38cfe0a9a05ac3df09be1b0413a838f09be062c56d80690c560e4c1e080b9068e1c7407180e5016a19e21c7c7e70a7226bc4078adb07820e3c1a5833d0bbe16542e384cb0e390e3e1e080d1071d19e6138867887eb21b41fa45518426247a05ac0b50aa11cde1d582f90ea51bee13e82628deb1bac0ec40bf817e0e422f5c73703ad05963d885390dea1644099847102ca1bea2f0c9630bd5152e4d785e0826f19fc2a581370955218633f888c89d716542754761935e14e41ae47478316139c22a41e983d206da2f5c95f059e14dc430434d8bd60d3234dcef706f61a6a1fec55f0ec20ff2047c747011d1d5e1e582cf0ead0c9e193886b11ce193248fc15f03f52466349865310dd1c0e0a9870290c310d4238478b8f162e5c3c6462b85c218aa349c3510d261f42045c08301160c9a393cadb02321c9a211c1530862108a406c3c1101919c603483c111ce0c9a253cd451a9a129a0b1c4e515c5044656d8119022105460b1815110c1169e70f85ad0b4e38cc71a871b1c5623b43068671102b35dc13f4303922a0bdc1818814922b0bdc181839090f3183443c491381421a0c1534909949221b443048ab8baa22aa444c1f71111006600d80188d132ea423f40198032007434447959c8216c22f3c1b50bce1e52483c845115d032610580c90be113be70f851709dd23f61d5881691f70f0406886090fad0e861d083bd072923d64d7852f06b915661058209041e1ba42ac48059a9a1aca1d8c805020109ce436805481df0b7407740ff876203fa0e4c1c904e523c643b8aa1147123be4ab8b9f12a90a1e3f1828691d716bc39648e9841e092a46bc79f08f11a9e173838d041e1a9a3d1c5950fc61e8a46ac4bf103d0bfe0c782fe909709fc148411f8b26212a07fc0ff023e0ff2159ce8f0565092e05b824a8ea702e43a948d38c7e38aa103ce91056502161038084918316543f181348bf725942fd479397061e4a45fc1bb05f122e62c889651275223639f860b09551dbe2ca87e30e21129e253888c854f1cfc305876e85070a0c15348b58d6608f2455c9af0a5e1bf2451c5a30ac122765b184a281e71d1c3f180f289ff276427f424b84a205c4125489b81560ce243cce2b10cb390440e4829867a0e8c40b474d85f20c0233cc20f0a1512363058766838b12340e2454f93b61d3433c868f0a9d209673f8e92881f103c20241c58cbe0712004ca8700111d5e5be855e8b1717442c5459f85f2141a2a9c6830aa503be1a380ee820306e4167856081c32b843ab81008187030c17180e08ad70824009856a8523167c1484217842e0a422d0c59f0b410a3610b85a083930724146428383920a0a2d8c8250b61209e4128e6a903b2094734422f845e20a20fec1fd105109fe6c8827e8fa334ac4134105857e04123adc0cd0eb51e864328ae28c23171c40e447983e611e227fc90109fd178e3e88ae28b1b029c3d0455d8122163226ac3d702ea117435842eb90e20baa12fc7f704bd055e1f3815684bb135412e43db8bc62b8210fc8790c21061e1ed855c82fb061c56f407b90ae087a01cc17d00710126024811b03c6016c03d47cf867a1f3a02ecadb0236017244cc33d074e181a265c61d0f42132a44bc8fb03890aae15585589127224c408c2d9102122560b9816f03311fa616683ab0fd22d6c1c9481182e62042449c34905f20f940ab48919aee130a447ce711cf1087619e821c8ba7174c2eb81a68feb02bc0d3477189c6082430482f90a2906ce4d78a4d036500a601484a688df0b34237426d84da080c2f841b38fea1dc20d8c1b3160206c20ffc1ff104d1a9635288268eff1c243bf488d8a4635da142cadf1a1a1a2c1424129993604a464c40cd88122ca42014039819a00e212ec46909660972125c271049509761d7825d0395222e41f88df1155206625f84b7103110e6521843882af05bc0ab48899542220443446818d023c02443c147033108a60358228849b) (ReplayFast.packedGroup 6 0x17760058d530b0d172e6a98d650f59008e6ac800b0a461662010c021004600745448164828305640a0452d8fde16542ee852d0ec905a670f8e2702d1160e77385b50e5619142c145938b5e2a2447740fb95ba03ec1c18355037115864b280f511dd152e06687b30eb514760588830891b2b7c109815f11f1043e030810e84eb09d43c8448389c61d0a229c12302521474267444d8f021b821e9c05b07a5110e3c38ade83db2b7c0f6844283a72b7c243815d0b9609ec03481d288872b7c13d86628483236c46841ad8b261e6c4b285608277164c41e40fb8a7203ea00bc2d7108a284c517875f002e1fdc54082d70886114c1738a13145e13a447288df0a9620cc2ca87e315ba14f40d6814d028e035412087450919005e16b8845142628bc3af84830b2a2a0416b88451456284c274876311ca1d145408845089a1d444ff87f10276005a3b1c7630d0619f418488f508d30b0423444838b2a2a043b484930905186654f8a9b0615120e51782d7142621143af43c995be1bac0ba81d684c70f2424182628b972b7c03484870c310c661588784808f06640238318802b005400984e310b10dc652d863686d70dc41b586ea8a6307f42be87bc832f0b5c26f8454832b176437e409195ba02540488a5b0a62172a0c1c3c101a20cf41cd4181832a060c0c081970b8a225a4abc66d08fa21a23fcc9af06a91ed60e981fa8d270a94452439387560b341c945ab8b7a21ca133ca7d0d5d0936133824c89af1fe4106442f8d263a12214c2af085e10a2236c25309ae11b43da45a58b4a16ac38a8e2a929f19ac3bf482b9a8a16f227ac3c1017213d23bbc7bd06711a9615284008abf0a942af447f88fe1ef2253c7e30b2a2a043bb447f8d4a129c415401795c22a0442282cf08fd003e0078017041d1a863cc84930d41253617382e9041d167e408859e89eb19ac1f584f4821b01a41e0810c8ee30f043b8482f86121a8641786a092430cf41c4461995be057430c423d9b06248411e494b9a2a21ba2aac6e9017f0eac05f427f924209fa253cd45094e080c2aa49438042008c00e84b70f25213e1ec84ac86ab14e41aa459b90ee2b74528859a906b26fc42989508ac7213c41a8562925f35946bd418795c60cf425b81870db1220e70f851711051ec657182031285166e4d08539101e03c42cd4629925e054a1b7c5950c51001e7428e8706de001c3d84947928e2b7a4a4c1a710721d7a155c2ab15b9236e06388da8a531f8c29442878e2607dc1434947890e07ea4a2cadd0a7215324a1cae3098e0ee23a6c74d15c525060f3873315b91f363e68a36908f01ac33681fa8d771a1437846938f623a1a18fc9af063d14fe52d86850c5d08ee07881b880572b7c0f181b500560fda002c1230d1a00140f4423195ba1aec4944227847608dc118822715c6142c56d42ab8a7214fa14bc56f052e0aaa0adca8909510526263830105860be40a4815a898709dc6a284b90f7a1a4c2538847098524fe5cd88a68d7f0f6421684068a370cf428d40d9818a03642ef40c181220fec35f40118182011400841d995be076458581da927b0f1408e4921840620166a288048397095c0e5491385ca000c1064807859e214447f87028cd3279c33445559ab2148c40344e789ce2b8c19e8076888b03e41858a7d14b2155203bcae3041e01da150c445054123ee52f8a650c9122e6474889d85d20db2446c2d70e8d1bbe25f85648db32b8c10784768a8b118416487568a53163c377421b95c612dc1ec821a82ab131c1ec815483e314a42a281f08c4f399473f85b90e56170431386d890ff01c43c646bf8d7e17223fac75f0b1e0c2227fc87f09fd11de571889d08ed1e4e1ec82a1836e112c150478982be05743c445cb95ba172c29f4791816a2b723bfc33d09dd1d7e49088ac8eaf05d4358462b874618aa117c22f1a3e07f430d8cf919ee2ce469040518a7a01422f0c5e115b903863af80e08e6f0b3439b46a78eae2b82327c2e90d4d00fe04b864e8023004401f4137826e2b72078c0f115b904260848adc8eef029c48944a181321fd21cbc9bf072d0fb60488776840b2d0447d411f823e2b820adc3ed040a056a1dccae3077212821a2c34511710b2e165888c8c831e4c3c84071842601c21f5c2e30c8103be1f580ee8b17240c2c5456b801e15aa1e3c9b7078d08361068e8485db137c16b8828803f008c00f81e885770aec17645839dce1dfa134c58304d124ee3a284bf0945126654484988ff3070c17244fb8ff213ea49cc7f70fce091249bc2a5019910a62148b3108492496280872887072b74528853907051b1e27c86c68feb2b7411c8a511249045e08b87f4926b1cec238462b95ba1f844db83a7125214e437b862b114d24ce1d2839d0dd524c61d2839d0859113e14e803c872f272c227839685430a84066420d9d0e1c64106492f95be09c4269492995ba249633d862e8de72b6c1e08069006d17362ea85cd0a5e0e12228cf1b08a21bcc31c44419e36110c220863892472b841d3808906bd193e347864e8bfb0c24436882f0bf90a5614a82ac92432dbc454491f8b46254a43dc58f0a491dde43d81f70eed246614e840291f315440e9cb3303a523de10787390c8522e60448084911b0ac4149466f8d8219ba313cf131e021c240208621911e3a522b4c5690c4e18842cb89b706bd)) (q (ReplayFast.packedGroup 6 0x34340058c850ec6345436f84fb0b0e39747a287f1103e191413f8adb052216b41df858310ca1f5413c8e0a80c72b8c1c187e315ba1b0452880b115c226bc0d985950a7211c4042821300d60f64181834b0bca0f2c35384bf14f620dc37b836f037a158432c81a7151205ec20881bb09520be403183f686072b7452886c10d460f641c187e301622b844d782cf0b2a0c6c0a6808510da14e41c28ae1059e16543f181510a720c843e385df06de0eac56d881706060bd41a087fb10010c864d7859514a21b0443685390fc60f7411388bb122a22bc1528837107e0d0437b8320870b0c8c300850d0ff20ddc1b788b701ea254c24c8800864320041b74279860609e20a8ca510d8214e42ec880b13422a843c388f115c2243c386838515c60f641c481bb054612dc3f885590826101a05acae3118622f456e815105c202d4570833d0642054456e80b515c2230c45e831686432b8456e8539063629440fa88a7136e205c56d431795ba0c6c52881f50c7d054646688c3119222f44678add0a721f8c1c186c114a228e451d88f101621f1c18b8151029e22a445789b7135e2b8419e838906ce2a24089895a862f0f644618add00d60c5c46188bd0bbe0e4c300431795c20cf4315860706420c5c1cc460784260cf43f8862b0c0e00d456d88170cd6018c403439387262b6a3ddc9a1015224fc3dd484b85c209d2424ca4908e628da41ac38f072920ce11184048847108c0b248319a8a16f2413c2d30aed040647e81008e631cc417246fb898a0f1437d440f854612dc01e408995c20ed404483648663234c198407d892201f4207461f9c260f42080c1010c3d12163f584850e3710540fd446d87b223543b4400590ba001423645a79c3e148c6a28d4d1ac220542d387d5077e160c4328e331c6a221438d88ed11e60f4c15440e38c7a1e9407140b1817a02c423843ed87da06e21b5cae1054612dc1b3803d06d51cc6398842e824f02f4058854c824b2b6c22581270249207628088168d472b74342831a88931124351461989aa05f428044458fc603e430c844483672a6c0d943d18ac60f421b7c9af06dd201e02c81fa86470c8c49486f6900b351442d46279cba189a3e9ca5f148a28e2155c2ab15b91f46386878685571a1415547bd85ea1e8a2c8c0bb01620dba1f3c6850b2108561f3821486cf2b8415184b706cd0d9657082a3096e0d7a1b0c7e306c20d9425f876887a720243fe884c81372b6c04d811907990ca64d08a490bf9007600e801b15b60b1405c83d283ab294c1944093812602540ea45d189be2122198c865066217423dac4c509822bb21b0c3670dfe0d842cb89b70fc6187a368c6d1146d1ece113871c84772b743fc823a86df1f8c1b747ad896e207a3c8c4e30ea11e2e32d858f0c39098628084d484bf062c358405384be014c130478793421522212c20f048d10862108b63084901b6243806c8ce702dc3394785897e11da3c0c78f091a1e3238ac2d711f916c6230819687f71e5405985b087a321942e880b38e2a389a02ecadb0782017204ecadb013a01a416280b307a1033e1fd831f034d009e56d80cf004d1d7627083df08a915463c785510f1507d60a68685096e07d2155cadd14b60aaa1a8c3510fa234343bb475181a209c411f47418f6a2b7a1ddc5230775179e56e846b0bcd0dae1b5856e8e0f14dc49a406d95be01a4138806c8dbf21bc32980aa8ca3296c32841d58dee1f9c0ea46b38e821e32350c77710b519be422899b1159197e2ca8a810b3918fe29c89a1114d101e2038b47080518366b08814815702ac3e88d0d1135161657083db908a2a0434483da81d7161407545dd8f361a822e8ce431039172e72188268b63390c2d845a59c82209a2bec63f0b49158e31f8e2c8a6318342d2422f845e354227dc22f1aa5002e117800a83fb07f46a844b983fa354a250c1fd001509de13b84b888db09dc6a743518f7a0d42204c7bd0af902ae055835087db158c0d342878e7e0a1a070c75d01c1060e2718182805700ac56e4081810201f42098408802b082c00a43b3921620d2086c10d15b50b4653e87068183029c403401185a2004204cc093018100fe04c803e828305bc0a041bd920606f20d6c5a30359060632f818086730ecc236426b949e2a644d284fa812f02541f64085812e1282011c22704d633dc6868023067202ac642402384d633dc30d81fd010a008c6ac8d0d1a2a1f442e588051095021656d8531010a2b7a0f7cd1f03de3482135cadf15c6177416d82ff190602ac2be81fd004614c40b18d451aa209ac2e845dd954214c2135c5bd1a9a0a44425827f04d61aca2d5c5371142227c353453195c614c456f83df09c20b5c0c5845b0d61152643586de8a632b7c56d804510da14c457184e304060b6c56e831b0cde05341f7856b0e9914c6686822f004635643a885d10b96201442542ff808a138c12588e9068e119a10ec2c30795085e16b84df05fd03ae2c380ea829314c46c185dd1aa6085c4398d450b7903ae2d58216810b01140b1878115c602140c282f9098e1f0a042c045018a058c3c08aa1043a2b8457187d30a9203ac0a48349010905262ca8ae307ca0522022c04503120d1616c87b6843b2b8c1a2821d05b21e823c0c20315c51d8e055857c8ea302ac642474388e61442331c3e90ead19166ac8523125d) (q (ReplayFast.packedGroup 6 0x9fa0abc0411e8a18b20a8c2f908ed031e52580c6829f248c374414b88fa026e1f4809a821716bc3c040af8e7e168c3cd8550815b02bc05687dc818f1f8436086ba81771a4441e86af12561432058c2e109dd026e0ba85b080e3103438d4043808601642c2404384060f64263873f0fc601ac28d8ae10b2a26bc16180bb0b8e2b6c13d8503016216340ab87c30e9a224c46082a902e6000c28e809b0086112c438807081770f64263851b15c20b0c4d785950e7e1f8c2c88503103502c63f18add0706021452886c101620542054c47d08b6065a038c9af0b2a131c28182c307961ad406385350d5a101202cc3d9029d00de56d83c102420e7a01ac7450fe1002e3e0800a80672b6c05c809a80172b8c271800a805724244f6875e802b2b841d1836a80171f14571801500562b841ed800b08ba165410987e300d60f7c23e86190e820d2410587c30946105420284bf001f2b844d782a50d121ad2005cae307b200ac57083db10163a6c0d9886d1e36147c4d785951cb600547388d0d001632143b18d150dbe13ec2c382130fc601ac3fe880915b63d1401a803706920d1c1a5889507ee003c4088e0b00660b8c6a285bd0b42169c3e48d5904061644263805880672b844d7806b0f6e15d4019853d033e1f1c30e8a390a7602ec40c8a430f5214142af40598586206a007c2f9001e050201bc02b1e36005401a8f4515b6148c570880b1d3621b41ed851f0b2a396c7388d0d001632143b18d150dbe13ec2c382130fc601ac41884af0216356402c8d451a9a358440a829100e22b6c57083db135e16543f1806b08d60b3417a87bd080a1e643cf879b086618ec00180bb0a6a1644225861d0b8e00dc08c825d10060e3c12d40719c16169c46488cd090e0b745a88741029614243d7854700e101663f1802b15c216541ed810b1ab2005478d8035190a34343b18d150dbe13ec4188f4515b6202c74d851f1cb639c4005858702f62b6c405881710121ff40d9886d135e16543f1846b11fa0bf420287a308661e643cd80590f8e184451c80a90c7501663cc8493135e16543f185910202182c167889f00b105ee70585a11026169a038c0710da9042e3ba846c8153290c226405990a213c201acadb10121ff4570880b1d3606cc1ed851f0b2a396c00a8e711a1a002c64287631a2a1b7c27d858704261f8c035866d14be232c46287410a0a05740b38d590c8a241401a8e0b08d61b840c0805905fa0bd440b405995c216543f18405082a1e8c37787fb0c1500d64678f450b42169a019c06b0aea208c3db8ada80570054109806b15c600ac0ba847d02fa0fa41fb8adb0df60164109802b002a05d4035831310121ff423e848d15c600d4524886d07d205f419e89a101520b5c1c3838d0a021774038810b0aa200cc3d740a993421764571886d0cc61184550873d05a21f4405487bb02f60fd202cc1bb05ce0ba42a3820f00b106ee23e8ae30df607940f083e9067a198c40b845f073a1ed42588564806b0054015817515c60cf4109806b0fda0f7c22e83d515b611f430c83f7095e13143a08035006624cc20a810b065e0e3c0ce821080571f2c015417b94f2032a0a5cadb0426121c3a08509016a2032065c7e3061611143b5858f0d060c22015c02b149221b400a821300d621a451b848911761d0456d83ef15c60cf41c489ed00c61fc420e875f1022156202ccae3067a0ee425184c1096a24cc41a402b95c60f6457184b710da3c6c19e8f45002a145c7388d0d001632143b18d150dbe13ec2c382130fc601ac3f88565103e191413f8291128612bc26280590cda106c2068487019a387c151829d0b5a382c3ea879500562a8474d817b03b6077c0f181e70ade08340e0858310ca169472e8867135e389c709847f0a722944378867f0f5500ae56d8227044a0f740ea81710056052c0ed80cb0d2d016657184b7067a159426284af12862b6c3f8874100b21054066829d0a8e2b6c1128171061a032c314417b95c605cc10740cb926600dc108838e816b2b6c1e0866b019602d20a7c33d096e12b2031c2a505461d7a00acadd0d822b743f1801514a202c200ac01500c60e0c042815080c700545708add0a72084c03585df06de2b6c05c8121079a16bc2ae8383059e2944109806b15b602e4090821913960f342d7801515c2018c57189af0b2a2b7429c87e304621b6c0be814f1016085a0a7c88b0ec20ddc0a7895882a3175457089af0dee0b0441b86a6829f245c4004015802a2b8a07dc9ab11c2229a05ac0330215005619e806315ba14e410987e300d621b418d8383010a1b0452881f50162178c3f683d5151202d400a85d50dee08a41be855b0f36168c1e7822b0f19005656e831b03ea1f8c1138225031600541048449124a0cb407d40b58fc62b743608a5101620c6c0fa838310da0cf429c85d91016268418b859b09920ddc1848493074e0a942d1836102261f62031c06315c62b7404286a3063605340a88a510d8221b419e80b50f8e1bdc56d83dd091e053c45d82790ebd02d619e86a3096e2b7452886c107b21f8c042831b029a0544058838310da14e4109806b016a26bc2ef836f059e2b6c3e780b90242272c1e685af0aca2a242c986d5123622cc45740b5867a1a8c25b8add14a21b041ec87e3010a0c6c0a681511d360e0c05882e51e3602d470f85171ce2) (ReplayFast.packedGroup 6 0x12dc72e8ee702720b8c23f8a510a720244050867f01fe1bc2048c2e512260c14218893680ff0f6457084b7067a11ac151804d0fd608542098293017d01be0038ae1067a33dc30d8c85015612e441884ed07b204a42918d590942166425b847702f60a4456d8add0fc2031444c8e1f074e1adc3858e7112423d1454f8a9b1726397474d8a510636145c29c804d070605342d6847101f609e41df806f0b063c6c228844108fa100419782a500c6105445287f50926238c18485eb0c260d6c451406f9d0a3a1c17289730869013657084b705460bdc02b809a800f2b8c2718ae3018a001c438858510ee1c2a003c007135e2924253858b09fe14a40798309034e14bc483401790da0c2410b4007800e005c44085d9154226842a4890b121a07dc424873f0159005612e825102e22b8419e804d08d600540d74007818a01fc037886d0e7e001c5d687e3015a11cc2c480f90cd2124c3af407f95c6138c0038ae315c20cf431c83ef15c627bc4f48091006101be56d873f000e289c54f8a9b175a01bc35182ff15c501be4f489ed0195001e062800715c62b842718898800f2b8c2718ae30d460b6c00380bd002e24245328a5f0cda0314037407b900a2242037c01715c62b8425b833d08ee11fc72e8cf90c3607fc25c864504fe06ec2508587052215f41df8e711cfa16e47a2873f1d361a8c78d86390062382c70988831cca188473c8041056a07e43918e8f029e2b6c7388ae1096e33e430d84a103fe12e42c3833d1cba3c6c7a28477006211fc13f8e0b052215f40dd8e13077e39f444185b91cca188473c8041056a07e43918e8f1d0a3a1c38c837301b6028400189130896054c0b6806f084205cc03f807b05760baa0a7c7df0fca10ba06dce871d0a1abc089400795c61a8c16d80bd002e24243368a5f14ca2b8c570833d0f0a11fc72e81ff19f2186c25c864504fe06ec2508587052215f41df8ae315c20cf43c2847f1e8a29f474d83a707b224844fd84af1ce239f42dc800706ca00c406d8638800f005c57184c50d4609744368a491cba2b8478d8e0b1c26220c73286211cf2010415a81f90e463a3c7428e870e32001c1b9856f08ca10ac24a88e70ebd02f65718ae1017a131c490413d85ea053a09cce0b1c3e345443784b902f620ac14882790faa14c473e879510bd02f657083a7002e2b8c19e87e10e7e03141ca89cb0d82122c336886d0a222a7c54d8a4b0d0a12dc1ec86c502722b8c1ec8ae1074e0cf43f080c5072a272c31c886d0d82292c34289fb027a000c18288e50a6e026c20786f102b2112c05e850e827b2b6c4fd8a7915c22b8c19e83d9095e12dc36286a304ba1f8439f80c50c720e9c1ca886d0d82292c1c7816f013614e409e41398d3202441af82a513fe14e418286850de222a409e813911620c240b5891e827b1a1437888a9066604f439785f50c6d05be0b7815903ad045e4e589bf0f9d03fe172872f0e6102ee705825a81372b8419e82d301121552048cae1067a0eac01a869906c901de4e589bf0b021f5c07f401795c601dc16d801680ef2b743f086c10555005e00b84df15c5005e5718adb0b0a21b400b8077108a052c5248091113a02e404d82e711d10246540873f11fe266c33785fb0afe0c2203bc01715021cfc56e87e1108a296c0488add0d0a1f8442283a7067a0e5c54088ff13360d342fd807681230bb418280ba80ef024456e8a5b0d821e9423986350ca1005e56d8ae10172005c03b809b8e162b8a03bc2e705d22b84571833d00ed005e00b873f013621ac10f85d90fc61c4c4d0878700161f7452485dd1216045c320421f95c60c8414385d9064205d423e8213084e134c57183e90136292418c889d15c20cf400b87c511d20a5413e821f0a9e1f42143c89d11d20004143432195ba1f8436082aa86330b9c1748ae115c60cf403b409b95c611f404d8add14961b04342862e802f2b6c57180b9154213a418c80170e16161218cc4e90d4602e45508ae10e520b9c45c4313937e214c46e427d90d606dc0e0831284c7131413e8262862f0a941934313934220ba185c47f04950a2638683e3034d049e472812711b1076e0eb81db0cda0a22181c571063206620a3c16d1225012e104814080630b4c5708add08d60a8c1d18ae3067a2b7425b83d90fe20d9420780310dd222540a3804b08150bf66ac85230c1902b63f18097001602b20cac99f0329085e33388d910ae110a0e9cadb03a506067738f4515c6399c73f8e9300821c2410b8eed0e46060474742e38a2e387c3ea87951dee0dec7738f451c26220c05986270a3e39c42c1412995c60cf43d64123824604a43c941cb88b212f41db81ca85af1764360859a85a3116c44642cd94a2099215ccc851136343213cce0b1c3e145c43c426593360c9212dce13110508c632a86be84572a243e1419f8d1a1e9c0cf40b38b4a02cc2e542299936198464c40cb81961d7a10bc69d09ca0ae2108c7e10142029c43041e98afa06ec0f441f580b60fda0ddce1f11a606ea02cc4e300b107b64a1862883d30efc2c141e18a2e13ca0d8cae115ba11ac40882a305a606c449188868097012c22541d5813e028413241bd83da112a0ddc51710c906ce67c8776833f18940f441978a46356442e8d611122351442d41819ce239e20becae10dd612c42b7808d06ea0d8a0bdc4b91056))))) (q (q (q (ReplayFast.packedGroup 6 0x16da094ce7d1d2904662508598822f12842c341119e8a15ea07fcf4507e103ce7a2838a81c707640ed40db90fa0c4a065c92115c503162078ae0800b02ac00240c189b61bea051c7ef07cd02663838adc80db01b456f408789b2072a03fc33b104d01ee2e88ae28023028c060400d801a0042037c5ed0131017619881ba802f005c571404d87ae010e23e82d0806721b47428e870e32083426b837303be23940a983f70cda2082018c86d00fe06e2011c045041d00765328504802f2b6c011827b01720f64263801700ba1c9c056401780460b6c436802302ba131c1ec8adb04f600c456e87e10d822944021848908c60c44043843110ae0b141c180850a7211c400b806b006606f200bcadb01720f6413d80970582005c225800300b6007416782190b5e210a00bc1c10222272c00b404395ba294436087e107b2008c01884ed15362a7c094831b0706021429c80430b2a26bc2f08471012e0b041ab83fd0eaa20dc37b81a706de09a407685e48047138c56d804d15ba008c26a82e71171008e0268add15b601bc1a3802307d623a2037c04d15ba2b6c01183c107d6145416e88e88047008c0268e9b1a8a356464287630942148c2cc8e0b19f202ac25c86450b42145c70f85ad1e362b740038adb1a9a0bf418582e2809b2b6c03d804d09aa0b9c45c404d80f62b6c026834700de0fac474406f809a0cf472d8031000e008c7058d59190a1d8c25085230b32387c28b8d0d1a2a1b7c25c86450b4216b41df8e71067a396c78d851f1d3635146a682fd04f23d142c1404d809a2b6c03d83c107d6145416e88e8809b2b6c528886d1e3600c400380231c16356464287630942148c2cc8e1f0a2e343468a86df097219142d085ad00de396c1df804c80df0f6425b81170d8a01ba056c487084501ee011886d00f602b401840bf9a3e348438f81eb0f6902b61088a510d821f8439f8539135e08ec1a780fb06461a441e9857880ff0c24302404d9ce2147c74d8d451a9a0bf413c8f450b05008e56d802305fe2b72011cadb0d82008c19e87e10189008e56d82ff09c632143b18cf7015612e43228a510d822b6c436807b0912001c1ec80310df6343444d80231cb612dc026402391fa0b4c16c80b90e2a3c6c1d08e71000e1fa41ec80230a46356428f8e9b1a8a353417e8d611e8a12bc0f488910db2216c25981ee80f701ec72d8f45172613b456d80311d3601fc1a483471ce21efc06280ad0d16092c02588b909ea3c6c05f40ad95b601fc5c9807b0f7e03143ed8a9f153600c456e821114a21cfc43685390b2a26bc056823a818b00c448282ff008a2b7417c8a51042215ac2d5884080ff0f6454f8a9b09da1cfc56d803110da12bc3e5807f018a0f044098481045a098c30487b30b5e0ebc3d7824b023a1e3c56e81c70402294406540c580fe13b401887db0f7e2b6c43683d900f6396c7a28a9f15363a6c06d868b0496012c0ee80c51e3639c405f40db8e7e2b7452882110a7216544d780ad00a9032e30283f8818b11742808756817f145c6ac8c850ec612842918599000e0dec77b851f1dce04e468640ad81f60d3c1b786570dc101fe3df87cb000e0f6403d8e5b1e8a2a7c54d8b9309da1cfc2918d59190a1d8c56d80310a3e3a6c01187150fd223f416982f305b2119c17f8f1b1c3e38cc36c87af15ba33dc73885ad1a8a12fc2fa8a51042202ac1df81fd1a1a17842de8d4d0b06226c17e8d610376224442d87a70ff606e203dcadb017213b444c85170f9e272c70f833d074e1adc00384b71ab232143b184a10a4616640188e9b07b211dc3628d0d1a2a1b7c25c817b0c8a0a442d681dd08ce082470589251e360b8c23f8a5100df1f8429c85950ec2180448d892d11ca038a026c0b905462454200814d063500c6018848315c100ee56d80b915c20464046872d00761b9a018c4e3006101260a9819b054100c6018804d09aa0b9c45c8ada8063013416d8d5915c20e9c19e80c5072a1c2c29180071e3601344a1825d0d1612dc56d8c8507420f143b1817d0942166401881770d8206c467c8d0d03fe382c44d84b910ba24bc17e8d610b4214c403d40319ab2148c6428763094216645708adb018a1c2c0038f1b00622b847388f1b0fc6001c1ec804d0d160dec77b851710da01bc25b833d1cba3a6c7738a5107ba14e45328d0d1e8a248423b8d1500fe21bc7058139097205ec41885a1012214c405080ad09ae26d433c8048806333e405584b9125e00c203dcae1096e0cf474d892108ee01ec03f80bd9c160b8a018c4a10972161c57084b7067a3a6c23b803108fe05ec70582910a620b8a026c4e315c22b74360806f0fc2001c1ec80c50e1633dc30d84a1096e0cf472e812908ee39c46ac804d0a46382c2cc8383190a02ac25c817b10620a4413c8531077e02f478d82e905ce139a05ecadd14a214e42388f4510da3a6c2c1894d1d0a3a1c17283dd0fa625cc078873514ca1712037c4ed15c20e9c19e800707b204a401a87e3018a0e5444c86b70e16248425b847700de01fc705825d0d16148c6ac84c5095e2a7c54d8b931d362b6c64283a1071e1d8c25085991a1a345443784b9106205ec2d08531015a3c6c2208a1308fa0ba417383c902de066420a8923065e0a94031814d09261db430a8617114902b668a886f02f6145c7058ae11ce20dec1ec8ef71e8a) (ReplayFast.packedGroup 6 0x35142de88731cba09e40a48e0b0a620efc56e8d4d07b20dec77b8ae11e361ec47388d59116a04e42918e131106399473c814f00d62b6c0038033006a001c6c18c8515b6183c67b80ab0ec612e46a285bd10e6397413c8e0b1a9a2b841ec87b1116a384c4418e65096e39c473c814f029214c41df813915ba0dec77b8f1b031a06140c482bd0db20e9c14e835f007a1bfc02b8add14a20634342862e80af3b9c14585c102220a0c07984f71e26134415980571d0d00ce339860f15ba294401986850dc61b0c35e8713051101ae773828b0b82044414180f309ee3c4c26882b3040e3a14743871909f225d4140819f099a216c02cc89b1a1900d60038adb04e200d4570800d0532022421240578fde203c02b403b8b8205da01ac033110226fc570800707b212dc15183b515b602dc138860f15ba0cf43f8804501961d6436c84af0e8a156426282d310ae104c1cd83bd006a2b6c570833d008a0f6415187f1019615642098ae1000e063456d83d9096e183c56e8a5100762b74528818d0d0a18ba01dc407029a18ba01ac673049e1fdc06e822314a21ee4342812700d500ce56d8ae1067a001c27184b7109e148c6c18c850c1e33dc0558d451a9a22d46ac83d906f600cc241814902de39c405b83a11d36397401a8e9b15b62b8419e800709c6120c642860f19ee02ac0a48d831a8a05bc0198d4d096e213c45a8add14a23c6c0c6803a806b19cc12782571dee0efc67b80ab0ec612e42de887304f204e47058e131106399473c814f008216ec2e08f1b0aca04443da82830e3e03cc68684f711363c4c42d8034807733dc0558763097216f44398e0b15ba0b8c342862e806b133434082810d8d00ce05b8ae109c61c2c19e809b08ce06143c8402d813a0c0a004c809001100667738ef706f605f200bc3ab096e0cf4046802d06d1001e003880b002d001e00383d915c5001e39f8006802b1a6c057400795b60054243803515ba001c5708ae3067a097405c83c10182074c01d801902361c7200ccadb00d2121c4a184b7015a0a840db8a89098211940b6811d0f3e042c3964015806a2b7400a817515c62b6c22e801708fa0944138864f0eb9005678d803515ba05c4003825100322b8456d8271002e2a84019851715c239c456d827115ba09440b88e1f15c633e430d8c85015612e408b837b1dee3974773805909c6142c32280cb08fe09fc26281bb11a60a440b780150c8e1e5470585b31c260a2c44185c11cca044473c81c9056605ca044c185001a2b8414c82bd0112064a04cc6770131021e358839b077a1a7a03dc653129501be07981c880cf03cc141405786a604f408940498bb21f4201acadb01722b8c1ec8ae1067a0e9c25b87e1002e1b0401a807b09be11f439f80b1095e294443b86c5072e01241cd84d500de02a4033898104e203c43a3808708ae24f403582a5053a193446f805680cf00d45708ae3067a001c25b84df15b6012403783a7072e0f6436280b9073612bc23e895b12a206c42d781150896062c3a3808708ae24f43a584e7053a0ab4033891880d71bfc1af85970a42044c3ec85af0b460f340358314815f0adc07940a987b2062c054406f95c22b8c19e84df096e0f6403d86c509aa294436087e110ae21442b9805788fa062c13886d900be02bc1d8809907ed012601a8ae105ce0ba4273403595c62b8401a84e315b62b8c1ec87f10c121dfa01acae309c6001c5708ae3067a12dc738838915120f6440f87f1006a005c55086c111023c6c56d837b1dee0e9c72e8ee714a2123c1ee84891a1a015c024898104e208d46a2806f045e191407b8235002e26fc44083d915c20cf41d387e105460d9402285970ab21484095841d0612211c46c40f781ee1a34184863e81ef04a44a1836d0c52113c36c404980ae005c4408a5115c22b8c1ec87f1006a2b6c0d78049002e22c431f4049800e2b84571833d07122a2400b89bf074e1c0c0d88aa115b61b044408a51091202e44a885af022a01245718ae1067a001c25b83d9103e35143f883891512005c4df80f7074e1c0c0d88e7115b60dec77b8ee7046a09c472e8d0d045e191455086c111022944244819f134204a2024c3d9096e250c024411595b6046c02d811483632b84046837906fd06be360800707b22b8419e83a7096e1f8400b82a306ca0d9c06285970a4204ac3818113027b000c29b844b0eb504ae19e88570aee008a02bcd0d002e2a84360888114a212240038ae115c60cf425b8e7107122a241ec881f0fe200d44df8adb01720dec77b8e5d1dce0e1c01d80570256001c5708ae3096e0cf41ec87f100ae005c458863e825704f44c08271046a3514117864500de067c0f681299c3e145c7058d59190a1d8c29181190b4216b41df8a5111021b0456d8ae30fc233dc07880ab057209fc13c8139032e384c4418e651cf204a414585c102220a0c07984f71e26134415984d705ca016c1d8406f815e168c3cd806b0f1a01bc095870c827b2b6c570870312a203dc2d7872d0c96046c03588d90612070c0db83730e01015e57082a3027a0bdc02b419b84f2055e2d986470e56055a0bbc1111e2605dc141417d82b21b5a0bbc4f701e505ce26e80f282df387c28b85ac813302640dc416b8c7a0b3c4e58b9f11d62552069c28f1d22034a0aece8f053d056638485c2829f39fc74a41399cfa)) (q (ReplayFast.packedGroup 6 0x203c11d409d8cb6058204dc1a10f6d0266528886d0d9902360fe8116811339e400c408785c2020e06883c1078501ee1ce839a80ef214c4ae4073908a296c3b0406b94a21d82033c4e31051016e70f81e08007000c57140598176218a02bcadb04e21bca027c1e3006f09c40fa40199dce16d4159828b003100d603d835080670adc00b402d90da19d200bc0ff00cd005670f80bb000d00367898e7901fe1c941418eed0029001e77b8e7100ba191c02082b51cca39e401a400389c6001c56d800304e202dc01b800d000e000c02b8adb0c1e2b740c481850066266c05b848700d209c40278033000e2b6c3078add0006015c43b818d044206240c28a51002e1b341f7818b147209c408682f90b5e1ebc016404f8ace083c1588adb078202d418b80ee806f092402c8246805b26fc46386d4802f001c56d80b7000609c402d800d000e000c02789bf006623fc43b8189030a00b40c683d915b602dc24380690c1e2b7413883c1021a1bcc01b82f9132a1c742d781ad002e046c0e18799089602b41628a89055e1b541d984211192057c2e486b280b7092402c824680af2b6c13880b7009e092402b824680b3082456d806904e202dc1e080c305f202d438e80e50ea5015e56d80c30ee1013e0c4818515b609c405b877107820be4122839501ca1c72006c4e3001900b61ec848708520554016400d800e000c0068adb04e2013c56d8003001a082439b404f848e061439b4045896e0af423b400389c6000a011c79910a9005e0188a510f4a0f1c3d54003800e2b6c30780b704e2000c32180330316005c21e849d06960cd412487f704161d141f4847d060e2b7402b886d14a217bc022800715b6183c01980b70c861d14138818b04921fdc2f783070416015c56e8a8102762114182802303710116027852714f629fc56d8271016e07044b281ad0f3604842b084ab150e0534022805b0432272c0b388570e0a057c320813f066614e4300404f80ae0c24300850105f2013c3db404588961bd421d80830805008e28080770f49005e001800715b609c405b818b04921fdc321820b0e8a0fa423e83070066183c56e805710da29442f78017013e06b4293879b02421264255816b0cf60b04488891704dd005e13287ab13622072001c0330a3e39c4035837b1dce3c6c77b8c85000e2b6c3078cf7015605246c18763097202dc1388d450b7a21cc0b78d4d1c3e016419a8247116a234c04d85b300060cf472d81bb0c8e0a2c2e08111050603cc27b8f1309a20acc73c83471cca008c05d40038066147c7388c85000e2b6c3078cf7015605246c18763097202dc1388d450b7a21cc0b78d4d00b20cd445a8e1f11a6026c2d98247041608243a2824904ae1fdc127806b06f60f647738f1b1dee12bc04480071b06321456d860f19ee02ac3b184b9016e09c46a285bd10e605240b78f1b00d601641238d4d066a22d404389bf006623fc1ec84af041608243a282490fee093c56e8389096e2a242628003006623fc0038adb0c1e1d1456e8b7d124e148438188ef10ae168c16682a3008a1562001c69104b20b3431e83b50546000c374801707360ef411180728113396c0dd864705161704088828301e613dc78984d1056639e473280bb0756008c374829b073616541de83c5085a20ca02cc0330a3e39c4642800715b6183c67b80ab0292360c3b184b91a8a16f4439816f1a9a387c0c2818900b216fc45a88d3013616cc17c8033000e360c6428adb0c1e33dc0558763097202dc6a285bd10e605240b78f1b00d601642b38d4d0b7e22d404388ff137e21b40c4820f0e8a063428f8e7106f60f647738ef715ba02640038d83190a2b6c3078cf701561d8c25c80b71a8a16f4439814902de3c6c03580590ace35342df88b5010e26fc4368189041e00043a2818d0066147c738837b07b23b9c77b84bf0932159447f8089006601ac1ec80071b06321456d860f19ee02ac3b184b9016e35142de8873029205bc78d80590ace35342df88b5010e23fc24c886d0312083c3a2818d15ba249c4778a510b522b743f7808c8113396c0dd864705161704088828301e613dc78984d1056639e473280bb0536156442b808112a2294c044409981322b7443683d9071212dc14e8a89013a294c2008595029a1fbc388409d91fe2b743f787130119026672d81bb0c8e0a2c2e08111050603cc27b8f1309a20acc73c8e6501760a6c2ac88570b2a267c13587ff020a090404c81f28137145c3ca409992be23ea046c9bf00022b7409b863d0d72175c0f8408995ba1fbc2d489bf15ba04dc31e86b90bae07c2043ce9b08ce02f202cc007031206140c6803300d63b9c78d8c8515b6183c67b80ab0292360c6a2816f0fee088417c85230a3e39c41bd83d91dee33dc0558763097216f44398d4d1c3e2b7423b8301097e12dc6ac88b51cb61c5c1df81bb0b66191c14585c102220a0c07984f71e26134402082b31d3639e400888ff1cca219c7138e15099a294408f80991a3e016442d406b800e00cc56d860f0cbe2b7201ac7250d020dec01d40338066001c56d818b09c202dc321827115c20c1c105824f0069015e0c783e0806b0fa423e833d074e030428084af010d00ce2718adb000e2b840198271006a2b840198189030d00d612382090416253a019c035000e360c6428adb0c1e33dc05587630972) (q (ReplayFast.packedGroup 6 0x94002820b0412020c56d4025804e014456f8ae1015a2b8c0028877134208dc30480250e2621dc5508a490132012404a8054804b2b6c02b802480371c6448982e5003614d4018402587b212dc10580ab041e05e403080250d5200c6150844b14a61a4c0664027800a2b8c1018ae10412082c56d808313422b7c03482710e8a0cf41e080d1093e01d45708adb15c600143048183074a03441e08adf04e210fc01886f3096e2b7c131802680eb2b7429c8a51015e1c743c584b70eb201d4184403195c62b840028adf15b6034421f82090416020c43b8a4915be05c4304806904e200c41fb809b041d020e335808280eb0cac1ac887f07e5014e6378777039e037467c4051814e0014571820b16822b8456d80870e260214000819115ba1fbc0028b41010e0b5c1ef820904160b7c23d86cf08b202ac0cc806115be09c40028209168223dc39c8695004a0924028807500a502160428add0fde174c08240ab8686144a053cae3000a082410582df168201be22e83d70da5005e08884f7002e058c03740738d161a8202ac1f710ee292455089a1111217344244031890e03bc15882a50ce21d7a016ca5b107212ea013cadf0e3a2b6c034827102e2121c1fb81250c5206740d186f8800b0014571400f8d1601ca002c3d9005a2b7c00284e5001e01540168adf000a13941ec8e711e3600c4007c02d001e029c05087e3000a13941c18a9b153e05043f88ae10b2a26bc45580e10e7e1e642c580b106960d241a382f9112a19ac56d83c10f6e14f4411861d0f8e206432084a9025e1a3c16382a7034e16bc53d80ab0872009a058c0c10945003e56f80b107be0014272802d0fda2b84425886d001d02c605880cf067a086a07ac06902e21aac40940cf816200b400284e515c226bc2ca87e301c203dc04f851d01d221b41398a070ccd02f656e85390fc626bc4558437021102c600284e501620f643f840b1800a00b478d84e5017a001401687db15c226bc2a187e30b2a037c56d83c101620d2c2f2865b0f662b7a058c005005a1f2c3ed84e515c226bc2a187e30b2a037c05884bf08ed02f6738803081632b844d785950e7e02c430581b9020603d42ab878f069608aa058cae1135e165415f8ba90ff502762c785a30c3a040c477402d95be00b400284e50e9e2b6a016c11b005a030c570800509ca043a016cadf10da046c56e8adb017a001427283d90fe22b843fc802d0d0e321428f8e711cb63b9c74d8d831c1631bc2048cf706a212e408b828d14a214e43f785171e3602743c880b51c3e35140c68831060216b46a6813310e6356445a83bf099e09e413b80bb0b66133439580b0817b02f40678ade82372b6c56f811582e21e42087c4b7067a11da086ce0b15c2396c2c2851f0c3e3b9c0ab40d78b2a2a042f480d70e221a0c16740f795c20f6426385030439030625f88c0800b138c002409993b61b42002c0c1000a026402acadf0fda2b84455805510da003c56f40558fda2b842ca87e30e7e162c08480a7014213540a082a905d212fc0a8400f8fda2b842c5873f115626bc2ca858507be1f8c084845d09aa050417482f9094612fc007887b080a0c2402a8433141618ec28e86668133030478d8e71000a00c61ec87f115c216544d78adf0812343401a84b9022e3bdc72d851f0b0a3b9c4058e9b01320d2c2c688ab06f61f8c28b8e1f1c16148c39f858b02121a2c06c85190b4216b41df815704f20bf440a84c70586351443d88c1005200c40d940d995be102468680351a8a353204cc37b0a2e387c7058831060216846a285ad1a9a0efc17e819a80e73514014400589c600140868add0fda2b8406c8adb0c862b7a002c4e301ee043467b8c6f15ba0304686877715be3c6c2718e1f0a2e360c705840906a212e408b828d0b5a01cc06c80c315b6321474d8751013200140c4818507de14643a68873116a0b8a07bcae1096e0cf423b40c395ba1fbc29c89a101ee165441680c2821b138c56d80d10be209c456f404f82e2013a085c845150219f434184690371042656e8539010a294405581a681c3131c1ec80cb058622ac3f189af0b2a140c22388370e921da446087651036038429a85ff0dee132c56d81bf0782043c3a6409d89c62b7456d85df0bfe0274067c1cd0f21030e56e80850a72294406740c1818603041ef84df05c2042413a8ade8183138c060410989be2b6c3a78ade8183030c08580c1021226bc2a185df15ba2b6c56f8263090e01a41e08171044e1ecc138830d049a04b428581a3033a079412982308213177c56e8adf02e21d4456d409d878209c404e871c8183030c086858b018204342ff802081832b743608a5102120302010cadb0e7e2b7c3e4848100ae16bc56f817104e201a424383d90c52251c0108788821b2b7c2ff80c3021a2b7c2ff85f104e22b6a086cadb07821e44138871d039a0272085c4e30b0a0cf425b8476820b2b7411c859a81ff2b7411c80bc81ef162419f40e5835206ac352878281bb0d5426740c389c62b8419e84b708ed030656e808514a21f3204cc4e304e21e442f8809915b902f629f8adc8173223c0a740b79ce204e205ac3470692064c3c840b185020602044c6471cca022203dc3bd00f502a629c8602813b2b744d7886d1272027405440af90ee294431f40ad95ba1f9c16b40ab90ea0c7a054cadd14a2) (ReplayFast.packedGroup 6 0x98478d8e0b1c3e360c2048d4503fa191443987d51a1a00d411e80bb1c2602cc0e18517011a0a342d687950a46356477b80231dee00143a2802115c62d04101820b0412003456f82611e36382c70f8d83081235140fe864510e61f546868035047a02ec70980b302e21e640508517011a0a342d687950a4635643f9857f149202dc72e89f313f639c47328e790172009c74d8713004a074467c828900921a3c26685530502079c27c8adb006e081c26b82b502ba00ea011cee705c63a6c0118cf9009213341408051041a013c56d402387b205c43cc87ef14a21c3c33f84c900461dac2cb82a515c212fc066833d01960d7c2628381048624c2013ce0b0042387c6c1800515c6080c2048d4503fa191443987d515be343401a823d0176384c0598745001a1fcc72e8b410a2e023414685ad0f2a02dc0e18007041a013c56d402594f229f4524886d099202bc01689e70c6208e454e80a30e5e0cca006c0210a2e387c6c18e0b18de10240028ae31a8a023414685ad040607f432288730faa1e542918d590412082c5a0886d00d23b9c0128add19ee14e45288351047a384c05d80b3005e00143a2802515ba1fbc43d8a5110da14e407d800d135e06b40358a7f14f60d3c32b891715de2a1c04e400d800a2b8c3a2802515ba1fbc1018e0b0042387c6c184091a8a07f432288730faa33dc1a8823d0176384c0598517011a0a342d68795013e0b942da887b097e01a47738b4115c2397419e8e650eb202e414580271d360104006402f861209cc05788a9114e2b8472e8e9b054a26dc25b80b7067a3994395803d01721de40cf80411dee05642688f1305c600340198f1b05ca39c434d8501045239e477688171a1a320c069400d9dee0dec2e084d11ce20032013c0250e26021448585a3013e009456e8a510fde14e44d089bf0e2602140178076804b015c28f80210a2e387c6c18e0b081200145718d45011a0a342d6820303fa191443987d50f2a009c184802508fe02ec70980b30b6a33e40348ee70a463564104820b168201bc78d851f1dee00c4140806080af008428b8e1f1b06382c204800515c63514046828d0b5a080c0fe864510e601a402b8e9b1682082c104806f1e36036445a82e280af008457180051682082c104802715c201bc78d85171c3e360c70584091a8a023414685ad040607f432288730faa1e5472e8279016e12dc18480691dce21b42918d59134202bc77b8cf908fe0f6400d80bb00620a042668048804f0014571820300da2b6c05284cf013e0b9403480210a2e387c6c18e0b08123514046828d0b5a07f432288730faa08241058b4101a2015c70980bb0166009c1ef845d02fe140422a86e4804f3c6c039800515c62b6c0d68745096e0cf401387590fee149c48e856080e701cc01085171c3e360c7058c6f081200145718d45011a0a342d6820303fa191443987d50f2a16d46428adb12ca26bc2c78ee710da148c6ac8b410ffe3bdc25f83d900620a04266827715be33e4072843e80e73a6c171406f84c22b7a036c06900da3c6c0108d83000a2b8c10184091a8a07f432288730a2e387c705808d051a16b45a080d9116a2b6c03780050e8a2b8c101879b0b462b8425b833d0eb21e342c780270fee1db408389a10e2620b41d981a680df3a6c171406d800a2b8c104820b1682098456f4069800a1d14524806900da211413988f51502165404f80a50f36042c3b3406d8042145c70f8d831c1610240028ae31a8a023414685ad040607f432288730faa1e542c28e5d04f202dc25b8a4910da08241058b410e8a01b40028ae31cba1d1404f80a500ca0b9426787f700de0014571820904162d041308ade80df009c78d80211b060014571820318de10246a281fd0c8a21cc13c874500ca1fbc23f80bb1cca02e467c85171c3e382c046828d0b5a1f543ca80b70a4635645a08c83050a2b7c68684fd0d160a3c159815d056a3bdc01d406d861217f419480630ebe26dc74d89fd13f60cf41af8adf01b2165c13088b50ece3c6c3cf8147002901a65718585096e292443680050e8a2b7429c87ef0d0a01944a2833d061217f41b880ed00c61d7c2b489fb0bf21672013c0d1004d01962c786ec80771a041bd803a80c301242664057800a2b8c1018d83116a0362024cadf1a1a01ca013c43f15bd009643680a8804300140108b4115c5008656d83c1004a1654002874515c6008456e870f0412082c2ef85ff15b61fbc29c89af0186020c10284cb0e3a2b7a010cae3000a2d04013800515c608dc0108005004e2b8c56f8061004e001457186090412082c11a8225046e1f8c01285950bb20c740ca882300ca012402b81b505f20f9414b40619ce23a6c70584091a8a023410181fd0c8a168406c82fd0a6200943048209041626bc2ef86fd08fe0124709856307f602ac77b837b00c23c6c086406185be01ba013c027000a2b8c3048adf04122d040b88adb04e2034403480f5049206841fb40518b6a00c2024c60904120354032820e804f00140128ae310ee23fc013403186f6399c412828b0b82044414180f309ee3c4c26882b31ce239e2013c3d915be121c3048b4102e226bc56d827101a201b41e08069009e10fc379849f07ee009c0b2844b01ae06740d1808b092e0ffa013cadf090e05c456d80570c510096012800516822b8a012cae115c6)))) (q (q (ReplayFast.packedGroup 6 0x2b7c138871315c2267c57183d90fde1654002846b022a10fc0b88745035206941fb805f041e000414d83410e2214b433d85d280133434637801919ee1ddc570800d0cbe0dec77387ef081235140fe8adf006a16f4046859515c63bdc00280d1009a39c478d80090e8a080c13f85211ab20a4400d8197003e114c2618c8480132b84006865f000a2b7c0268f1b15c639c406883d906f63b9c3f78d450812343401a8d4d03fa16f42ca8ef7006e2b84006865f000a2b7c0268f1b15c639c40688d0d003233dc3bb83d906f63b9c6a28409006a35340fe85bd0a463bdc39f8009042200c40178039097e29fc53d82c302b6131c6ac8d611122216c3d3803280733bdc56f8c6f081235140fe8d0d006a16f40068ae10cbe3b9c1bd80d1000a2b8c738804d1e3608446a6801919ee1ddc39f8009006200bc1ec87ef0a4616543b78769029a1e743cb856b00721b040048adf04e200143bd877d0e9a15b44778189068a257c1fb853d0c66150201ccd591ac2224442d801f08a6130c64240379b0602d44398477060212fc45a87110cfe00ba019c721137618f2018cae107b21fbc29185951a8a0bf440a84c700520b0c68f8d210f4e1da416a879d136626a4208402f88123514046829100373a6c3f78ae10a3e165472d80050afa0efc0ab81bb08de0f044d8853909961c7200ccadf000a2044570800d0cbe11ac57183d90fde1654068827102e2012c00d859f095e272c1e283bd00321d14012401995c2034432f83d90fde16542f8850b049a11dc3d7873f0012084412981a50caa12fc31e842d08f2071c2928019080a19244d986b4804b083c010829b092201f42598405082e188a006cae3004a2b844058add15be045423f8e5b081235140fe8d0d006a16f42918d4d0d1633e43bb8029102a360c1018d5910b6133470a83d1011a0a442be83bf01a209c424f8005001a12fc5408020801b2b8c104820b000a0f642a28f1b08d6080c6ac81710e8a2b844cf868b0a3e148c2ca8d451dee31bc3888135083e0afc35a800d029a0cdc4fe84cf0046100477380510936321402d82cb008d00965718add15be00140a58f1b081235140fe8d0d006a16f404685231a9a1a2c67c8777005220541488e5b005e11fc10582090afa1ba41df8025037639c4570851f1d363bdc1bd81570b0a3b9a017cadf15c203441388add0b2a2b8c00285f10e7e00b656e827102e2142c129824d07b211ac025801b0b3e12bc23b83c5077a0e3c25f8655085a179c23a849505e20bec40b402b8a4200442f9860b028a19943b6402781b6174a012c03905f2204a011cc6f10ce3214119402188d60f64408801b041e159404084908037204402582f88033257c4dd89a90389005e07385f680132a7c004401595c2023c1608356801f2b743f7800e8017360c005400f8d861dca006c1df11ae05b2005c00f077500264e38008800b002c002820315c5002e00585851dce0034570851f1cb62b8c29184091ab2046401080051c16202c74d837b15be343477b8035097219140bd85a10a6209e41df85b50e56170400a8f1b002e3c4c26880411ce2191a00ac00b001a2b8405e845d15c60f7c26f800515be1d5c17482e7041d002e571800516820034002802115c60cf40118f1b10da2b7c63784091a1a00d4291817b1c16356408c84b90c8a1684298800b15ba1a8c05e838314a233dc3bb80ad1d36005464280a5099e130c1714015896e14e4705830900c6229c4db803d033e065c171400b9c1631bc0028ae30042008c78d84b700162b6c64280150142070c00d800d00462b8c25b8adf0d16008428b8e0b0a4631bc2048d590232343401a84b90c8a1684002817b0a62387c3ea87951e36202c5508e5d009e09e409184d71ce2073c323819700b2006200dce9b15be1a2c29184091ab204646868035097219142d0817b0a620b8c09181cf032d00560058adf000a008457180231e3610242918d0d006a05ec7058d59023212e432285a10a62321400a8e9b1dce12dc34585171c3e1f543ca886d1dee0b8c1bd83d908fe065c7388a5100a602444d78024802b00340118ae3096e2b7c34580210a2e382c29184091ab204646868035097219142d0800502f614c470f87d50f2a21b478d89a110162a840298e5d032e09e41ec801b1ce202ec044400b95c62b7c01085171c16148c2048d590232343401a84b90c8a1684002817b0a62387c3ea8795004621b40068745149200ac2538e5d04f202dc005854f004e3a6c3a28adb094e39743cc81c31e361904098801515be013c1064015802a11fc29c80c6805700340118ae3096e001419e8529149221b43f1830904e600ac524886d0e8a0c24417875f136e26d44d582a511f60d7c2cb80f8804f1c4c02a8095051100960ab8e5d04f1008e57184df00462b7457183e9001a0cf425b86c5000a21b405683830d82294456e8539067a1f8c11b820b0412140429580fd07220d7407881430c55008e5718adf000a135417482e7041d002e3f180650ffa2024005809700460c24417875f0cce26d44d589fd13f623ec3b540238fc61e6435782670a9e03e453c858906662522006c00515c6080c00687990e8a008c56e85390fde2944387867f101e0cac2c4894515be073411c86411282000410983f7041e1b22011c0050e8a00845718b410406082c104800d15be) (ReplayFast.packedGroup 5 0x34424f8ae3000a1b3436587910e8a019400b805f068a0fdc0fd853d02be15341878010802f2b8c107800101fd005603382d905a6083c009c33d096e11da008c73b0e660fb2006c85715be05c41388b2f0832038c25884a480172b8c002800700120cf40068011000a2b8c0038adf154205c4408804f10161c4c1d1833d10da002c2b880130412083c3748001052a07dc4ab80c502a5004e56f80051022002c00380090f41004656f8713154200145718add001e1d0c1f48042801b019c16c82d3096e1b62005cae315be001400380091022004c10580448013138c571400795c6138c5718ae1000e197c1ec837b1dce002447f8e9b0696351456f84091a1a00d46a681fd0b7a147c72d8ef7000a034402685071ce23c6c1e08e1f001a2b8447f8ae30696001428383c11c3e0ef432f8adf009a3c6c73883d906f63b9c3f78e9b12022ea46a284091a1a00d40fe85bd0a3e02342ca8e5b1dee002c39f80050a0e0ef41e28adf04e22b8c570865f07b212bc3f78595102211ac012817115c2197c002846b0e7e141c1de83c504e22b8c1ec87ef0b2a11dc126850b097e12cc32a842d034a1dbc0478475080a125436e86f705de0402005ccf70eee002c101820b041209fc374829102de205c41d83bf0752024c0ab801500ba1bbc05f8196801b360c075887302de0efc0ab805d047a140c45a400b95c22b8c3f7834b0b2a11dc25f808f11560b02003c4091a8a07f456f8d0d006a16f404685231a9a33e43bb8add0d1600a440a829115c62b8400488ff000a052c78d8e9b0696147c72d80d10a0e39c41e08e1f02de0efc2d98007000a2b8c7388ae10a3e141c1e08add02963c6c74d8e5b1dee002c23f81bb0b0a0032005c73f000a2b8c57085950059001e6c1826d0016356402484cd1c2a05a4003400d9dce0dec0ab4009881235140fe8adf1a1a00d42de8e5b15c22b8c002800d07b200244058d8301a203ac439801919ee005c3a282030416082411e8d590afa0efc00880271e35004600d8ae11016360c57085950fde148400884cf1ce21ddc389899f15c6197c1ec851f0a46351472d801d03aa1e9c06f885b132a133470a83d10046022200ecae1002214844df82cf0b9e007c31e4017801a0024570880b15be2b8c1ec87ef0b2a005c290867f0e2202d449d401795c200244058adf01a209c411f8ae3001a063400c8017097e02d423b401795c2202c4cf87ef0b2a1c443ff826b05aa19ec299851d002e03a406f84710bb6174c522865d003a036a013c45b0592097a00fc02b117e126200dcae10b2a1fbc290899f0e221ffc13582d50ed219ec4af851d01d2037c47d80268033)) (q (ReplayFast.packedGroup 3 0x2b8c00584b7000a2b7456f800f00120082007c00700122b8c1ec87f0801b082410586e900cd002e004800715c6001400a800515c6001c0048adf04e2034424f886d0016003c56f8ae301a2002c13880090be20014003833d019220442b8820f00fe0e8c10486e900f60e6c1e28ae3000e0cf4004886d000a0e8c12a800d000a2b8c003800915be0ce419e8271071212bc20e8622801f1c4c56e800f08e6292c3428017131a004c3a2806509d600640c4805f068a0fdc29e83ad0a9a1af4008401984161d1456e83a3067a083c2b8800100fe069c35c8857007e1c0c0898366802f2b743428a4b001e1c4c2398adf04e2) (q (ReplayFast.packedGroup 2 0x82c00883d9054612dc19e80d101961ba43ac84af098a01ec00986c1039a08e412480010766083c2d7805f0e9601e4111848480272b8c003833d0012003c002800b01960f6400887ef054612dc00984910826152a009cadf04e22b8c10583d9000e001415184b7041e064c1a2805f0a7a01c43ad4011800e) (ReplayFast.packedGroup 0 0x40018ade80032b6c003800900160014571800f001a1c4c56f82710412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400080a00000a0400060000000000000a0084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400080a00000a0400060000000000000a0084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400080a00000a0400060000000000000a0084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 101, 103, 157, 158, 174, 181, 183, 205, 207, 215, 230, 235, 242] 0x408400080a00000a0400060000000000000a0084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
