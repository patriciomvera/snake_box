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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229a167c0ef02a10b2631b8b850c710b1e101823e8577268415d41db83b62b7a162c8e111c62bba161c61f170a1872160c0dd02a10afe06e828702a2045445142bd880a2d2420342bb935e26dc570833d07210ae608a815084ef09dc57042b790da28e214fcadd0fce1b0414f42ab894a2b8a154c869054f20dc452429f95ba14e452886e6852f0b44165814485230544143885111b1023e047859915c104464a8811112ad0a3e397873504e90a360b0867b0d7a19ca124c2491682090a0eac1d515bd0a2e3f487f115dd0a1e47288df02a10a1629b88e511510a0e1f48281898e128213ac96104e909fe4ce899915dd09ee1d5839104f30d1c1a4814484ef098449a827592ca0542137c4c709921e3a134ca830951098e4808903029109865708931022a24d212fc4bb0ec9096e19f833b028909561a28343028908c67c08f90837306e46e7422f83723732114c1b91b95089e0dc8dc8844706e46e341818302339a10cc18119c9085e0c08ce284270604670420f8302337a0ccc19919b108060cc8cd683ff066466a41fd8332334a0fdc19919a1067e0cf8cba83f3067c65c41f7833e32da0fac19f196907ce0cf8cb283e3002c65541dd834e31520e8c1a718a5073e0d38c50839b069c62741cb832a30ca0cdc19b184507260cd8c20833b067460a41a9833a304a0c8cc05035206445fb41c783522fca0e2cad51091070e56c869683832b5434441bf87460e420dec6530caa2bba0dccdc3000237120dbccbd0d0e32fa0d9c1d115bd06b661585971859067e6578161196106666668ccf02bf057c56f4197997a2cac65f419399d233ac0c1c18d15bd060666d816519b905e664d8c99164a31ba07acc8301e9002e0058c95190605ec00581a3034e32540bc8c4518aa319c00581a7032a32540bc8c9718f631f46378c6318a606b4621417b98b22c8462d4179990630ec5898c3c801706cc0c081a718ae068c624819f1872066c614819902f6060c0c9819702f2002c7c78f8d1771002e0058bc682f305e45ea4197832e2f7a0c9c19317d9060e0c18bfc82f705ec60641998332306a0c0c1a7034606540cd819d18d631b462d8c55188a311c61e8c35184630540db819103022fd45fb8bf117ca02445f141b7980a300431741b3834e068c0ca8c7f190231bc0d58c6718aa311c0d6cc3318562c3c61641ab98de316458d8c5a835306a45f0815517c506a60c08be4834f312c0b18c4c834706540cf8c36832b068c0d38195032206046038c0918022fd45fb8bf117ca022c5f141a7833a305a0d1c19b1849067e0cf819d033230620cfc19b184d067660780031821066e60e8157183d06660bd8195181505ee0c1817b17f5060e0c9818317d5064e0cb819317b9065e0cb81991f1a3e2c5db419980162f120cbc17917a506560bd819117f105ee0c1817b17d1060e0c9818317b5064e0c981951f163e245da419580162f0a0c9c17917a106460bd818117cd05ee0c1817b17b1060e0c181911f123e1c5d9419180162f020c1c179179d06060bd8bd70302060c7c28f83175d060e0058bbc830305e45e5417b82f606047c38f85176106060058bbe82f72f340bccad71791002e5698bba801300245b5800a82ef00245b4800a82d700245b3800a82d300245b2800a82cf00245ae800a800f00245a2800a800b001457f800682cb001457e800682c7001457d80068007001457c80068003000457b800282c3000457a800282af0004579800282ab0004578800282a32b6456a8aea829f2b5c5698ae882932b5456c8ae6828b2b4c56b8ae48287002c5678008827f002c5648008827b002c56380088277002c560800882732adc00541379566002a096cab1001504ae557800a82532a5400541279522002a092ca8f0015048e539800a824329c4005411f94da002a08ec9d3001504664328006822f218c003411590c2001a089c85f000d044642e8006821f216c003410d90b2001a085c829000504264138002820b208c00141039042000a07fc81d001503f6356800681f71aa400340f98d4e001a079c6a5000d03c6351800681df1a8400340ed8d3e001a074c69d000d039e338800281cb19bc00140e38cda000a070c6670005037e2e1800681bb170400340db8b7a001a06cc5bb000d034e2dc8006819716cc00340c78b62001a059c57b000502c62bc8002815f15dc00140ad8aea000a055c56f000d02a62b68006814f15ac00340a58ad2001a051c567000d02862b28006813f158c003409d8ac2001a04dc55f000d02662ae8006812f148c00140958a42000a049c51f0005024628e80028117146c0014083800e14640024081800e145c002407f800e1454002407d800e144c0024079800e14440024077800e143c00240758006143400040738006142400040718006141c000406f80061414000406d8006140c000406b80121404005406789e60022031c4d300110176267800880ab0f4c0044053858e0012028c2c5000900de1488000806b0a34000403385160002018c16b000900be0b48004805b02b4002402b80ee0012014c0730009009e0388004804b00dc0004023806a0002010c0310001007e0178000803b00b4000401b8056000200cc0290001005e002801f000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6b410981fd03ea330a0d6c19319dd06a60e683fb035a07240d481c708790e0e0f883830292153c1d6437b82060dea15bca51056d0f764e7897f072905060b083dd028e050227ac15507590af621882bc8527000414d83db052513ce0b0818502b20502073c5d101cd0c4e0ab83128643080c190428385062b8a278c62116f6189a254c241166e09120b6c76d16fa1daa0a5c1650862054c0ef814b02d9129657184a916b61292255cae309562d0425244ef89522b8a250c4a115c513ae2558ae289d31bbc56e435f86be2b8226ec001105d136e0b48a7489b3001443344d382ee13c2268c1630b89133e49b8ae0899b24cc57041c382be070a265c0010525132649a8ae08987000c2b843d582c205021b0c36115c10d8e1b18ae086cf0d9c570416782ce0f5225dc1650d5d02160ab80848973055401c41d783ae2b7a24ac1690929074e0e98ade836b06d456e41af835e2b7203dc00300f506c60d88adc894f05843394289800e0a22251c6eb15b9127e3728adc89371bb456e448d8dce2b720fbc177156900260048abe839f128c57141c182ae16020cec00909f505ee56e814d01d203840e0404f809e14fc56e40bb83ee02ec6518c991936193205dc48d039e320c0bd81cf1906123405d819d18ea31740e683fb035a07240d4843d038e2fbc5818bf082f731bc639817b033902ee62c80bb18b5126674280411d0d0b9616f82e50289124e3f185950c45124639d8274887b10f460141cf839e3232208c4111ea9123e2088f52891b073c64741ad835a30ba1fdc3fb187d122e2c984858f361da2198ce33066238d223fcd6d0f3e35ba23cc7990cfe1db2239c7990eda03a43c841c595c20a94081810d038911be74289671d0d117e6d488171b4d11466bd8d6d168635ba227ce3311ce38d2226c38f16320e62225ca4b07850f8614383e102a1112606884e3049507660ec8ade888f0e545a7838e888b258c4af8aee88872414140c28115c5110615184b7080110fe1ce83bb07310c8e240817508a90c6629888a483e31af4361814883a3094412041cb841608240a241ab8b5618da0d3c0a10152228a0d1c37312ce2b820cfc6d10da605220ccc1550a49065e1918319071d06564368a49115906063b68b8b0ed103d648489070291002e0cb843f030206640cd8ccb033e07440e5800b032a068c0d38cab193232b462c81ab01ea316c64d85ef185903d66198c4701ea316c64d8c3d0c5503d662a8c4318a631a463d80f51921072e0e58c6303e205e463b41d183e205e40e88c7b1926002c656443f832633d20cbcd091a0e10fc67b819719f110fe0cd8cc7040208640fcc19319e5066e0fc843f039e324c0cd81d118f910fe65481cf191a320c6538c9b164e32620e7c19b18f231dc0d5819d8322317a0cdc191039631920c8c1cf087e11040cd819d087a0642220c1ad186110fe1fd8c40887b2ffc2aa8c00887736d40038db6887337bc0028df0886f37f44388dfe885f3aec4e78ebc88373c9c5298f2888232b8c7a884b91e9d102e7b881771ee507767bc80091ef507460e58c6903ba0fec0d18c448397074420581ad0395102e1fd8c4287ff378442b8de287fb1a143b243fb987616bc61e43f59932326c330865b02a10fce296861e87e321e44d0852f11490f8e29c89a106010f8641f88ac87a7229c4568537021a05421e8c9ad134e2bba1e7c4b909550f363cd8799050d0f1e00082d3078d0ec646888db0a920ec40a888eb15dd0ec647483b08797297c5228a3a878f0a6c14943c3947a2e9451b43b78d0a1daa1d8c8ef02a10eb62e4852d0a490e7e07780e90ecd0ce64978ae0866f0ce419b814e872f129c571438b93b2276c0a443878dd22b721bec63b06fa0e163238150870721fc442814886ff10bc218814e817b02f4060814486fb18ec065863686b324c457042bd82960af2154c271041b05c4124410b88522cbc21140e78b16187a057c7390e6a2bba00cc01909c62b8a020c97512de054201fcb2d03ad00f643a88a48077349469d402b938a265a00fc59f0f1d007641b8936803720fc0a840198036007401d803d003e00fc0158041003205541ac810b15ba2b8c52887ef01e60c5c17682bb061e16ac1ba88170f261e2c07380af099205241548ae107b212dc10684a886d324e4570432587b20c92085cadd15c60aec1878add14a2163c1b44105820a042c45242bf92b62e0c4ac42b985720afc30e437b906204140a885a312a10dd656f81db165e07521b6c2c5114d0da6143886d114d0c5e18b8adc86cb031c069863c86b73cec0b48f3c86b300ac00e801915be057413581da858f09ac163435782a220fc49c435587262d5c1c743519cae39b21a7cec902ce3b2a197cf5b065d0d3613a8954868b2d64254433f87be128a0b5c16b1ec90cbe0b58f62860f0c1c570432990ee2292192c4b709550c86106832086372b743f3831a86431e643c9431f918222ec453431b8d8203ce56e86e901e61b9a15cc0db05710c5e07d80f90dc90c562fc86070c790ae615c815085db0bb456e43138b8e1602188c9b713420e42187c2bb0fde0b0a15cc2b9022e228a185c85112b10c264298958860f0d8c5a483648573036c15c43039e1210cc7854301914a2e8445142fd92e22bba0b5cf5f02d63d82176c0e901da1b92175c88d112a235216ac8e314ae)) (q (ReplayFast.packedGroup 6 0xd343cc832102be0e7c074892102da256412c88570552092420f8add091229442cc45f5842a168c2d485ed0f321e4434780ed01d205b412c82a904922b74012818314a217ce0e584a3000217c629881488613080c57085ab0b7a18dc544854f079e0d34190839f0d1e1634490830902910d365708275099a25642c9885102a10c7e57080c50be22b8c1018ae1018a006c18f834d0b5517c60e7821106ae2b7c254825904a2170a1a6c2150f1e2e7c3cc834c863f2b7c5448b83079e0c7a00dcae31392006a2f7c79b0b461e3a18fc3570f3209c457085b30642163434780e902da0964154824915ba29442cc831f0312052400081ca863f294429886c3063e15f22f6c27502a221444ad45eb818a0e9c1ca45e9847e2cd412245db8a6e229c2e3c0ab070d14ae2958198837b29340de45c581fa03c43c845c395ba19fc3cc816c8b8329242dfc845014b229405288ac86af2b8413b82750b260d5a2dec5ab042916ee29a86470c4916e613a8151107e133a2d9c5b304ed16de088878f0f3205422dac6450b4218f200dcae10b2a26bc10185ab0c7a191c10a8a89079e006c2d9c39f06410c8e22e83228b632b844228a8106b116b629c8a5b114916762d381c088e311c422a459b935e14e42ca87ef0c3d16660c581831471006e57082750035161e243810b084e0ad40af8959064209d210ac957042a1e3a2c2c24f04ca092225fc18b030628da00dc27706d20d9400d42158f3209d2108ca83097e2b8206cc76501b21daa061c211042a06ca05fc0bf018605122c1ca5f148228fa2c0ca65001115ae101856a836b2b740d78b29036915fe29781988afb14c40cc43ef87de2b8a2bdc6830ecd037e57085930ed2037c2644579896e2b8a2b5c0c50ad500fe56f803f03a915de14c84ca8aeb010c061817309710c961928ae28ae7081c10281448ae30a74265456f87da0fac0a2456d83be078c0a7456b84d609440b8824a88971b0422545698bba07021dcc3b913622b822b3c2e705d205122b2c85309b9146e570899b06b1143e1ff8e7a8a1b398473d450b9cc239d2284ce391c9d07260e48e228a0f383c711443b9c1e38a221bc43b086d14166b98d868a0735cc6c6450183f6357227fcd491ab913f66a48d628327064c69d406180c2345a27dccfd1a2d13e60308d1089ef33f4688445f885e3c342878ef8885f089c2878efa844f10bc113850d1db910be2178eea844f117c113850b1d65117e21e85091d3d10f621c85071d1910e61ff85051ced0ffe1ff85031cc50ffe11185011ca1088e0fe845f1c7507f60e484391c4907261ff81c903fa088c6ec43ff87fe38420e4c43d039213fc6cf443d887a13f46c4443d841e13ec6ba420f83f613e46af41fb83f613dc6a541fb832610f469e41938326083c693419380c207ec689406183e6064c67f4039801e00340aa8061052e00e220dc7f102ee26b452e8a7f15691046554869888172a9c42541918322146a0d6c191191206b420d8ca083e706440f9840b19150d6e1ad84108a2f0d6c28b45138a26145a2b1cf071e3115867828f188abf3c1c78b455d9e0a3c5a2adcee31de915667718ef28aaf3aa411745539d063a622a8ce811d3115367418e968a973a0474b45479cae39ba2a2ce2f1c89150e7188e448a7f38c4723453b842e386a0dccd930371149e6ca81b88a4b35ac6bf45239ad235fa290cd6b1b01147e6a18d548017002c699451d801634c228dcc8903e5064628d819118c1146e62e8c7483bb3da40ee42199ece0772100cf691ed907e67b38f6c817702ec68d41c781763462005c0bb001634720cdc1c71a0102ee28d81f90432080405d819b1991146e0e38d048a33071c68141dd9ed607720b5cf5d02d510467a684108a2f3d2c208448f9e92123a28acf47091d0d6e792835a8a273c8c1ad43fb9e420fea288cf1f07f50eb678e83ac8a1f3ba4217c50d1db508be75c822e84533adc114434f9d6a0d3c2178ec2869f0d3c768450d8a161434758842f1d7d14361a78ecc8a173a74284ce890a0f39cc282ce5f0a073934280ce3708bf388421cc3ff1c19085e6ef82168427377410941ff9bb607fa21bcdd703f90ffe1118437087237541ff8de4887310e46f94437886e38020dccda5037107d66d181f4839b36840e6443b9b3a0722111c4ff044610ec6cd845f1b5510ee21d8db889ff361427ecd7109f7356c27ccd4709ef34e421ecd23041f343c0fdc19319f507ce64f81ac8327106c0c9820f03f6330464e81f28327064c676441b990e102e62e8c7083532fc40d4423197de06a20eec23103ba102c7bb41dd83ba3dfa118c2310836102c7ba441b83ba3df21adc35b1e72106c797435b86b63d0a1fdc3fb1e6e106c79643fb86b63d021d6c3ad1e6a106c79543ad86b63cfa117c22f085e3b1a117c34f1da908a6114842f1d8908a61a78ed2844f089c2178ec0844f0d3c7674217842e089c1ff8dec844f10e46fd4217886e3822109c213042e0ffc6f54217887237e2109c4371c0d07fe0ff821307fe37a2109c4391bed07fe21b8e0483fb07f40ff83ff1bcd07fe21c8df483fb10dc70141b9837207f422f8db283fb10ec6e041f5845e07d422f8db083eb10ec6df41cd8452073422f8dae839b10ec6de41c9844e072422f8dac839310ec6dd41c7838e085c05d8cc503fd071e0c98cf0835b) (ReplayFast.packedGroup 6 0x195452f82b582562bba00dc0c500360eac1ca839113960b6416982b48037006c56f40c784ea255a00dc01b018a12a412c8251069a272c2f58ae10b86031a1a6c01b039e0314254825104b22b8c2508a890c0e168c1a685c30bd90d3625b8ae080372b7c4e4801b0b562b8457182030b6e2a24192430d850e054442888da86130e9c1c84025908222a200dcae30406006c01282590b8609d42d589590b6e21445448151079e122a012c01b15ba29440628497072216ac57182030b6e2a2427584b715c6080c2db8a89079e2b7401880c5061a04ac5cc8599069a17d418483210cfe09c434780ed0049006e0628ae30406180c2de8a8909d612dc57182030b7a2a241e789af15c616ac00d85fb0b65125e1d383b915c6080c2de85ab15120f3c2ca85b2861b2b7410185b715122a1454383cf06ae16cc2e183210b1a04b42c34031818a00c41d5839507222b7c57182d905a6072c0e7849705b22b8c16981cb018a12a4128825913960c3416b85ab15c6072c0e7821115ba1284544858112a2255c429895f12c60a043c4878f0f2e10d456e807915c6072c2bc86850cf61a1c0e184f3082205144ef815713ba0f722bccadd0eca163449081f103ee02bc24d44978af22b82051c48d0146126a21aca45149e2bba1eec1f1146d0c3616c82d3056b2b8c0e586070b5502ce254825904a202ac56e8157016602b40a28765030a1a1c16383d502be1e22144cb89070d02ae12c825115ba14dc5288613014a02ac41b81f1070d018e254825904a22b7429b8a510c2602ac232838704e2060c11f40318062073c03180c511ca2b7c254825115ba184c2bc8ae082ef3bbc07bcf011e2500c62d58ae30406082c1048063000603140188ae30406018c06280f7063e0e841d784bf089a0f041df82b481ef272457180c50be6255c4b183dc80632b842f583a713960e442b388e515be18c41e283bd04e2180c56e853700622a24192403194a20a14453895712a21e243c78581023a215c0af879d0f3e1e5c319849709820a94316803102ee095c577824914be18ba018cadf0c062b741868adf04e21094018843503b2074c576822101ee0a22319cae309d6107c25884b5061918c62a482c88c5f060c15b462d95c20d7c1b3808d0347068c0a7430d891211d415b830d15d918ae79884891e651866289851102d614540fc832f04310c360c18584856b272c232861315ba183c4a88adf0c1e1e240af8ae302e2161418682b5090e130430c430d95c613ac257830c8c33109430bc42b15d9183e5718a8909d612bc1868ade88cb027c0548638861b121c0b8858515da0794215846502160c3424a41bd8c7202844538a430379180e12882a887bb16041ee45f395c603145428a8707bb23943098adf15ba094415485490c72235405086550ca6297c57783d1149a229a031c06307ba2b8c03182030bd6272c2f98a89064917ce2db85aa87bb15e40e742eb90a620e44ec84dc842b1e6c0a840938f361342031c0c515c22b7c1ee806315be2b8410a8ae3040617cc4e485bd0b562a241e7809302e2082c104856708fa117422a40938c062e641a6832102be1a3c1cf80ad1242256442988570292107c049809709120bac51c46038bf616ca2f9cae1042a2b7420d859913910f76254825904a2170c063c1cf042212845448ae104ea0d5c1dc8b9907ba133430380c70bd916665718add14a2080c57085bd0b562a245428a87079e16645cc834d0642170c07880ed0fd217c41e84025804a09222f8c2c514be136a2cccadd15c20d5c2d983210b8602b42c3c68f0fd20b1445688a7106e17c2031c0c5063e0e9c062831f07722b8c5708adf00c6272c1c782e305ba072c0e784a90422096412885c306ad018e57080c5063e0ebc1d08ae30b3209442b581710482161412482730b7a16ac54484eb0b0e018c2158aec8b332b84062831f07722b8c56e8a510b32080c57085bd0b562a241e7848706ae16cc190815f083e0ad44ac8539124622922ccc1cf0952084412c85c306ad12fe17182dd03950c7e1ca8b510721085618f81cf097e0854472831f018a2b7c25482510c262b7225fc57915c10c7e10a8ae3018a082410582030c3217ac1d3839116a2159c2d589cb11ca2b7c03c8ae3018a183c2f9831f0c062b7452888a9097e2a2419244bf92a21e243c7815f0c56239456f85f30c062b745288271063e1a142cc88d5097e122412481d904b2185a315c1c5109a10440e180e501c628da30cc5ab15c22b8c10a80c50c1e272230bc73b093d14ae24f84a304b2060c12444bf95ba1a145288183097e14ac246838b0eb207022ccc09d118a127c2cc82590491184e29b860c8c232944453460f91ca17cc56f831f0c062b74306ca510c17229c5cc88a88beb16340e045f38a9218da18fc53701422b74301863c842b08542f5860a842b2b8c0628ae1063e0ee41ee83910bea1284544821515c60c7c06283b9072217d426384a0842b08542d185ed15be1e64254879104b217da012cadd004a060c2f9460b8c16272c57182030c1a2a24192460d8b6e16aa305c579039d181e2508a89050216da302c5ab12ae0444160863c8c07094415445b78b6e18063cd878e8bff0a1c0a88841032917f62c9893a8bef03a40b645f5818a0ee41ee8ae11732080c56f830904e217d45708b99061209c45448b83079e))) (q (q (ReplayFast.packedGroup 6 0x7621b1c9a313360d7a0d8cadd029a06c2047c91f011e0d8a2cec44f1c79029645680a5022e0542238c5df0b39115e22b8470870b19141c2463b8c762dfc31f405380a6053a359cadd0d0a292c246433f95c612dc19f46938bc21afc2bec54f0af9077e56f815303be075a332c16502a118664d589b515dd133657086650999158e1188f030ac61a4c30c419b836e343456f8add19f2171c0cd8d151a510bd611882f48d6308c430c442f8d160acc0d481c5036e10ba2abc68b0aad089e0db82b30d1606a40e282271dfd0d3e345834e8a3306dc28c4437838a10da0ffc1c503fd084e0e282128a77071429d41c7836e071a357c1b7033501860d481b700c102ee0db80ba87ff06a40e281b707fe39d20fec1b7038a06a40fe41c9835206dc0e281c88a0306dc0d48500841f06dc0d4820e887306a40e281b70871088e0d481b7038a088c72744f9835206dc27c4193836e06a40c941f3836e06a40f94179836e06a40bc41fb836e06a40fd8d628a3f002c28f450f836e07140d4850e8a2708c4289435b84620d6a28bc2310a2d0fee11883fa8a2308c4288455b8566156a2acc2b30ab108a63458228845f1a2c755822e8d5b0acc76f46ab85663b82354c5d10baa0522152c847054a2b82353c18503120512352c7b70f660542229c4531e351a8e39f86a18f36060234fc32b02ce2bb234ec4cd17321322333c99f0ccd1a6e16982d902891a6657083a7060d193664d864d19311a5e62c85cf18b51a5613582468d273c5477b8efc8d23210c0a8468d8fde1232196c1a9036e064c686432b86560cb45764541937e265a294c5410a520662198c3311c4e382c709468984623c0c30b85630a2e1444340c16b0a2a0cbc344462b8f162e543c443dd94a20f7228ec79b0b3e1e32005c1b70a3a18ac68583ef0d02002a315c1c700150fbe2e38cf685673b5c1f78ed8836f32f465f81b7029a2b72118c62b15bd06a60d4853d046107160e282b315c11a2e75789b71d591a267b781dc8d03066c05d45b98b722b822d2c5df0b4a0702021c18915ba094402183b688f705fc23d845480b3096405587648033016400c84b88c07062c0c68a36891302dc30140ad891211f451f4091815a02440a441bb8bbe178c0a4412982522b82021cadd0c72010c0dd81b48cf3045c08789528a57266c2954677951213aa33acadd029207c433d80a28c73010c25c409d813a029c31c46738cf61232045c091011618da338c63d013618da337c6470a6a16ec336cb790c4118062cf86008cd719243258aee8cd32b8442386678b2a0d62332cb7b06d1198e3298b790af50df60a8854906f9197600c80570971196e23e84548cb3169418946558fde14e4161457b8f3215ea329c7990d061daa320c29d0c61044e4538113114918d629e8539097205f456e46338fee1fbc121817115b903e63b280f90ed118c615884ca8c5f011c25c42c98b560b22012c287004a0542316c28702a2210445640ff81fe22b2256c4c70959186e22b8aec8c2f0c0c789460f9dfa3c3a303cd1f03da34820d6c467035917ee3cd8593032112f63f4879702d906b625e84d283231d9c5c48768803f0a1c1e6801e82f306440bc81ac8157094405545f39a3e1ccc69045eb858a013c30545c79a3e079c6904427837a1022211c4231696109a2dec5370b8e184a2dbcadd0cfe1ccc24d45b392ca16844ab45af91ca184a2ccc271048504b60f8812c8b0f1e3c077878888230da406d83588387070c208868a8af3122456f452b908e0292279c4650c25129e17182dd0289102e46a8b9f11ad0f462a488d4877319ec0a443b784a205c412140318f3200c217acef7060615747808f130c310ace6e882a51ba507166e888471ba506f62168616832b095c1278aec825b19d4253412b8f2e04aa094c83f115a045c1b440ff96e222aa059c845032902ae3428adc80cf094456e8259076d017607f812d15dd00c612c82510ed619fc56e401b95c6031400d81290942073c5448031063e0eac1d383b900ba272c1c782e305ba084456f8ae1095202cc055858d00ce17d202ec01b025200c4062831f00ba2b7a095c79d15dd021e73e8e9280cf250c26440639d263a9202ec3ab07720e9c57080c50952018c05585a6806304a400d803102562b7c06283ab072212841ca8067039e017406284a904a22b74127825704b20b4c16c89cb00060bd417b88e50a6e29442a488d5143e028c1c386850d0e029c2798405010e0512095c01b15c604a40e780c515be12a41288add11ca184c25b8ae0810f272c1bf842b010e2bb404283bd0b5e18e2094c01b15c603141a68129063e12fc1d383a1075e0ee42268ae115be0f044e58ae30b56119424588ab108e0efc25f80c50c262b7430789510566125c0e5412993922b7c00d88e515c6080c01880c50252239457180c50c262b7430185490b5618e446a85f312ae02843298a070272297c4b183d1114d04a657083a702522a241924129825209c43018add0a6e294414288a7054a04ac0de8139143e2a8c552840b0512027446c81c50d0a186c051449780ca15d2159c2b30995122e05080990c710d3606283ab07220b6416981ca85132b74144852a837b2b74570800311aa027429586850d0e12dc1af8403011a0dfa094c8e50a9216ac46a89570f1e04e409488e50a9218e446a81bd0ca6) (ReplayFast.packedGroup 6 0x19663a186588ccf20f43334563849a099412144af95c612bc26084ea8a2b1e6c3cc812b11d6054222fc515065d10be25283ad895e12cc576434f8f061dec34b834e865b1e142b142f58f0a1a22159c77b0d2e0cb2118c78505e907163c286b0836f1dec34b87830e3e10ba0d4c7830ef61a5c38f8231036e0acc34581c50352117c1d642278f061dec34b871f044d14263c185088a8f1e0c2a343518f060d42030c69700c10ffe3c186970ef61c7c1ff41c98d2e1dec0e445018d2e1dec280420f8d2e1dec10744398f061dec34b871f087113e634b84f883271a5c3bd819282f31a5c0bc403b8ef600ea0fdc77b0d2e07ea28fc77b0a3d002e3bd800b1a86355a287c7830ef61a5c38f850e82d71e140b5432f8f0a0cba3d5c7831ca51ea63bd8d408f4f1dec69f47a58f0639522d8c9af0b6116d644085b48f472b8c2758b3f039d1e862e583850c510e6607c8276871f0e4458f8398842b0f04068838e808f1e6410a4039808e00e20a3c14707a91e5602380ce8ecb05343b245b5933e2a842ec854086fb2a842ec87dc8447172c4e485b506f907f63bd87830d2e07f4284833504451a063c285170d011e1e27f85038a06073219ac3351c3d1e167ab8a891eb11e0e72487831c922414725478395c20d0472544519ace11423c0c15f1512108a167c079010603a43f187650ed6163c16741a78c462dbc31340a9834e02a45d188aa8eff2b8447f899f09911df6570883f0eb91dee69a87451a6d1de657184b7067a073a19fcae309be0cf419f475795c61d5c25047758d7e3c02282c27f06d110de28284368ee70a8c25b84088ee309b406885e88ec725545d5895289bb052436584dc8ec30d2c1c741f383e61a5a3afc6ad1c551d7657089af0b2a0ce23adc3a701720e523acc87510f605223abcb5f072d1d263a38749029107ce0f9864c8eab2b844cd83688ea709d44a089490ce1061e0c3818f04f11d461dd83a107251d360e68d771b150cde71983371c6910f64cf843c8ce71214339402d86be00b41b3443d8b2a24ea0adc15b02810d3e38f834f036e07140d4843d1d45073638f81cc886f1c7c21b41f58e3e07d2293c71f0a4d06e638f81b883fb1c7c0fe41c98e3e0722111c71f04451b8e2e686e2897317344d08996896b0ed457040cf819e017c25c44b1896212d40f0474b896a134a39ec0650c691ce629c8adc8e6f26bc29c861e8e6b172c3f187dc8e5f11fc6bd40db81b6248c49080a48e5b347c39d8d208e5721444b082be8e5338cc47a8e3489d313a45b8849a8e4f01f404085b88e4b16cc2f646bb8d762b82002c00502a100be01784088d771aec13b47238fee1d92266cae112c2133200ac015002209e232fc65f0a6a1872390c25115ba2a0402c471f9b321fdc6cb40bb8176343468a471d9e1210cc785471b89be0c2619e83088bc3214c2a781488bbb0e6c1d783a115d90ab615684ca83cb17742f0814883c307940f08aec8b17162c0e0471995de1e7453d87688e2f25445d489528df7264443883908d5733e427d8add1a5234ac2e38d0b09ed19ce07c815081eb20dc07a84dc8c73205c135878e85fb25ac17e44cd9086133227ac07109e9149606986fa8593272416444f583e213d2290c5250a4235b46b78d6516863562069c62101a6187a2adcc830d2e05e22acc63915ba055425c8149009e19ca117c22f0ab507fe1178558839b07340ff41c7838e34b205dc0bb1a5d156e355855a8e2b1aac7784217869e3a2c75142138426071410b8e1c8e27084c70c46ad8426385a1a7c34f0d5908a675382288dfb035437e401d95c2266c41b8873014a0072238c8ff0b1a11c2388c2dd06761902383c9af0e0d0966128825901561232387c3db0c8118ce3f18632869b2d041a642eb90ea0baa2b5c4e30ad515a63a4858d0ad102d602f80b48c370fac30d4665921a11c219bc8ed066e23d4332469d8d3a2b8227dc51909f51c3640b880704911c2e528811288cf211452488a488c7119c2318aec8e132b8c27081ce8e0f16544228a8112751c1633d87648e073a94114470183121bfe03284b88dfb035c0a246fb8226054237ccadd0a5a1aca37bcae309c60e5a189c58b062507de54c8a7f03ed109e2698426835b06b457681bd08c6102237ac40308120534529848c895b080c25646f387ca0f9c0a24135826a1d9202cc7f30d0a04d402c46ef951212ac1ec8ae28b5b21142d645578aae156205ac0b502e618e2373c6e708de2b82376c99f15c11bae74786e98d5a3a841a741ef9a3e07bc69044919a3e34842f984908dcf3a141bc8e8680c739f403182288dcb38cc4738e34866b38cc5aa8e3486670ccc19a8aec88ef2bb423b81e503a91b8e4e2899f132d1b262e985890e861b2209acb950ec504c60de8131026a0dfa36fcd5908fe35846bb468d95ba14e434646db81aa159a0bbc5110d5605da014c02906e91b5e78985108ccf199c57046cf8fde11e2366c7990321181633885870c091b2e485890d02911b2648685a90381186e1a18299059618c222cc4590c3511466be84511ab23582363c247162e08fa362c0cd09711a960a280bd09711a1e6b686a51add05360a6868715b91afe3558eee8d7716440a846b995c20a841b0cae106ce2c341b046b7900e1e2235ac7e30b2a187a31fc47d15bd0076570899b0039177e56f81d7160e)) (q (ReplayFast.packedGroup 6 0x177a449c55511a122460b48aee911f201c3154505888a1412155c2ab15c50ca65248328841b09441064297828a0a5c3fec6a70dfd171656f81710b891cbe6a68d670e5d1ec63f787b08c4716544cf862283f707cc28c8d150faa353c0fd87fc911b292c51b4827935e209a3d0c07d0a6a1e82303c3c5077a0782284ce0b0a1116362c687b28aff270c2bf41e99a3e348456f860703d1222e22e847a818f161c06342ab898e0aaa157c37f055e10a2443c9af0a721872200c9b7071d00be017840086db21b41b648838222011a437c81710dd1ca673c87290a2117160f081d881fb03f441485c4817f02fc1c843fd8b1a0ff243ec5f30e5a0542382c9630e0921ee33d85a68b5b26bc2d640fb8cfe126c07d816c90f319fc41248738b2a0ff2091c1230cd521a64d7853906011d1e0c584e708a907a60f4814e8e0b257c13a853710d10c6643c83188c1f3bdc181860e899f1d1c382435786ae09d426743f787ee10a22d3c2630b4d21be0af81b28e631cc42224869815e0e1a433c48b013a128a294c529029121962aa80690c6d06ae40381aa90c7054c218842290c314e4528875911490c9e03483c111ce0c9a141cd451a9a0a0a42fc4e515c521766bb81f4901f1ab4407482180f21a0c41047c9949221b43e4481d8a6a191c31045d58baa20720f2c19f13b60e2c40381e48ebb2ea43ae420585d2081242dce410a8d1406280872388fe10da1dbc0c5076d06c60da81b10e452166271834d0fb9032610580c90bd1142670f844f0a111456474851490ab0eac1c7484d8782034425f876090970e841de839490930e840de452f935e14bc1804847841608240e5869b09951b7e6a686de907f21b43bd457f8b56255a16ec2dd0afd20f62cf8792840308040ee483b92ae2e7c4aa437d8fc60df2419caa10bca1f02102c2e70f6d056e102815a9063026445547b783961f72208c5930f6d0da620880a506d100ae2f2802a84533a3c114482f8e2638aa416ce91045120ae2ca87e301f117f64b285fc90532e0c3c948278b22259449d48258e7e011c0b648238b2a1f8c09a428389fa1ff2103c2070505208639f80470edd0b0634182c083f307e410c481f8dbe07320f2c5ab1392022c0f2481d935e14bc35a481b8b26168c268481996c6073a409c57504f515964ec8564902305e427b480f9c56203672087a6901739c428547e5867a0e8c1c747ab84f20a0234ac1710d291ca674787e51e251a1e39f87348a0f1f3c3d587290a0e1a1c21b47d19c161f42402ce7f1d251fae54380088fa310ec22787ce881f103c2024581950e16023aac99b0eaa133e5be84ce8ba325944ac458b8ba2162a318c279088d172634184ba8aff0d1c31840f590e601d407a452790de17242bf42138a4e084a0dcc1b9042514ee293853a8f4b06e429d420182d608020fcc16b03f1151e3d285468f531e9473547a78f4a39a20e3c1c70f5102ee05d87a883eb36440fa47279a561e9a37ac0cd0de91c463f58ae28acb24042b244f581061c9a036c06d09e919661eb817508ba196a26ac9090fa1097626a825c8b63162432c40a98b622b82050c0a101511a4e01089cb004627141aa43db87b61c420bec86f0d2500e60be80388093012408d81e300b601ea3cac33d0eb517de19e83a7063d03be07785f68d6f16ac35b450f99061934287417385b205ca2fac205040e1a6a2d4c5a90be905ce0b987948a0735dc28148039ce239e2379c33d037d175e37981ce8ba7174c2eb8148812b02540a447c193861f023ffc5a109a111362718209097e09e4226470784ea1c1a01dc03b09f909b613682030bd11dc627182030ee1066e0cd87a68d571aac3d347ab9c7e1eaa118c6bf04611ff623f8d768ff72b7c68685c703f91fe634d862e89a7011c3c740cd88122ca42014039819a00e2234c211096e0d6212ec46909660ebc12e84d28feb1b1c12480c103951fce571820309c61d5a3f6c7151e01093609581808497093412547eb8de61de231dc5490c751f9678082290d7d1ebe3d7861e8fbf2b7c68685c7041d156e2ad81f3091231ba3e6ccf915ba2b7c68685c70f99130e04e84c28b3b16743d547dd818a07423ecce270f9d04ce09981308faf363c0fa47d59a521e9a3e9ca39175a28d23e8c58d0b491f3e71e87aa8f9b13dc01d45a58e8616923bdc9af0ef51f2651d8b93147d1f1e01d8d4e891f00ec27f432f891e0cba340c6bf1e8a1a020e6cd8b039914066378c830c9a1402340cf011e26144434040f78aba1afc07b81c48ef70a1c3bd47c58a6a229a26cc275061a05441438b9f107e13620f2c1e50292153c0cc47bd908a29243de47c38cfe05b23e0c99b10ee265a3dfca7f14f62bba2d3c1490ad3169c2b447bd8d0627fa284c5070a110246246809102691eee41b87b98e821d0c0a447b792ca1a721feca8107f91d964e485ab0c791d3e56e853914a203ca392c9c90e491016204840504221d922c5c74f0b151ed640b86c68f672a043d8c68502691ebe05086228f5b26dc4cf83908f0b072c2504783933e187a2c5c5a90b15159641e85648b6316542d84009939a00222dac8ff0b691aee26686ba8ef7182c29a83e08e3f058c0a846e391021b8a0e4c1c90a11026e04d861c8d8b175c297861e8d631e6c3cc85b88d2f235c5ba88da8d172a0433146898d8a09e22bfc54f0afd) (q (ReplayFast.packedGroup 6 0xc3200ac9c90b56080c1ec87450eb600542d483d1061a1e64190858701d204e200ac74507b207cc101875b139216ac56e855b091a172c63785b1055a2a6c54f801513920f6456e87450002214c11c81ca802b052400a8851024a1a3c39b412584061e2c19086d3008d00562d582030e8a25644a883cf024a00543bb80e10ed500563c583210f2e005422683b0855b272456e855b03e631bc1ec87450e6a067c0008853039608e64a88015079e0b3c19042258fc6165454087c0836b1aac09b87cc82730f3c3b5412b82e618c2083c86d0619005605a82e310e20ab2007c12b001e0f640cd813703961f340f98c6f0002201c3a287ff0e8a201c11c82030fc6041c00a875b14462824116822515be15e41a6847314be299441f8ae10f2a1f143ce87970c3206d2095c1cd0335041e3f1822d044a080c11c88070af21d141be834502722a6c5038a1d068e0d3452f84730eb62b7c41f8ae10f2a06d408389ab036604ac2d586208eb712141e7860088e71f8c40387990f8a1d6c570882b0b2a0f3c23947c5820e21340d941b5868e2b743e2804f036a09742578606889b0f0422647c5850e229a10eca890439003e007805f15bd003e56e819b026e1f340f9800f18dd030e14387c50c59003e2d58adf016a21c40e688070af2030c007800d0e8a232442f8a070d3608b40d9815f02ba1e441908a890f361dec46348c98b5621c4403857901862b7c007800d0e8a08e411681b30e6a057c0ae8a090f220c84544879b0d361dec570833d0649231e57086df867a0c920e6cd830dbe07323c3cd150fa90a0e34d83ab017d07d636f81f4826f351414182030f0d047609b811d024e2bba34ac2030d2921261d788488e1714e4385452590ee2b745288524909f26fc4298950906b268432a45078876141a26ec84f106a1372446cd651af5221e571833d096e0f6c35147d98716223238fce1f089e1f62283c8870a0d14964d085390e9e176c29246b78e5a1c7a314c99f0b2a18a20d3c3850fc6069a10ec15f043a1ada3a9c75315bd08ee11d8adc918b027c46d48c38b56270c08845538fc6154a3ffc6c9033e0df23d5c8070b56161a3a9c487036518f656e8539093d16463d58ae283cf079c3998adc82b716440ad43e78c9626f431e43e58aaa15e40d94147828e2b8c1f283e70df91cde0a886d3870a152432142a7935e0a9a0d3c58f034d179e52d86850d1908f622d865a828f051c570823d046e1de2246c6d30a4d08ee29c848c82b719144b287fe828f051c11e823701ae2b8c11d873702b609e4140414781a22b8c39b823d0e7e165440382370bce230c10884b71056051c450875306961a720a3c0c50fc6165457187371186084409a85690e7e08ec11b86b702be03840a386fd000217540a448c3847a08dc460873f01ae08f411d82370d6e057c0a38279039d230654484ee8e6f031456e87e70bce165439b4731851e1cc2444c15104ea1df20ccc8890331223e40b8807076d221e19a87ce823f234408f88d8835727240d5478b8f2622e43c5481b8b361fbc2ca8b85110d1ed644787b50c550306023827510360542008c0c1008a00420eccadf03b22c2c0ed471f8be61c7c0f446df8406351436f48bf90a21c5a45ec499000604c225cc9c510d612e245dc27510a223fc44e42cb95120b2a3c3cd5908fe1e1a15ec5ef061904ce15e81329157297c532812a90ff0b5c3a3486f842213aa426c15f0f211a8e57181cb072d18860af87928aa7163c35143d191ca0f42155cae3096e0f6415541c59cca39fc2a985570aba18840e24829902e16ac31b4819847e205c16440f38fee0944079480b8dd2202c748456590fe15921cbcae310320e5a3c4c3d90267053c1bf813282bb057c0ae878885ff14f417f88aa8d27155434988d0904321bc456465d8cba05123fec1750cb51c163fb87e304810e961d183a4838f071c68f80bb0d5e33e467b8b391a4114162828ae086af1c1456e41e593b207920fdc35715c104b6039812c802300443fe4193832607ea3d0c0790f4103ee07d8adc8bb7176c56e47c1810620823dec8ff0f811a1e54087bc81c701d407140fd81e203f22d4cb411099128648185a8840f081c571441188222b821a2c8070d0d0b2e571834509410a4e16582928f2320a43c8449785c6125a3f5c8150fd50b761f582dc8b17240c2c54569920615a207ac07101e904c60988e8484633b9c11847558eaa2b821e7ca89079d04be0978ae091731d1454484a0916f059424c4897854a033238dc5670e350c8e1ef832286372b7452885390635038e56e81f114a222da04ac0e301290e1e39d8386874b2b743f089b7074e22e429c86a9112e229a150c3a5073a07820d1c3a5073a06f2099c2a1019904c674386e7034504be14c835e821f04c4099812f06fd0436086810f115122e656e88b78cf61a32445c3d709ce0b8444548b195c20e9c044835e825b1a3c09648af850e21b43e285fe855b0a1c34b4295852a0ab2437cb6f115112162c78484906723fc419402783b2009c0d9462790de074e59981d285270ac414946219e263c0435f870310063a52278c4f10c4e18842cb89b706bd228e4b6897315dd228654484a0913f03142fb466f934219ba157c2af029d07ee0fd81cc913b26fc15f489b9d221ba244cc59706bd225e0698286912b2b7c2b6814f02a6) (ReplayFast.packedGroup 6 0x18603087d4817f0eac05f83910bea0a020d7c25d04a205c4570833d009a11ac0f081ae8ca3165c23c45df9c161942141cae1067a0b4c04482828af3272446c427d8146036407d8150833b131413e819c83af1b2c175814883ab075c0ea815f102e18aa0edc5df03b615e444940158a92191c00a414b829622f237fc34904f2129c37f468784120502336cd5908fe19b217acee71e8a2b8c7338e7f1d261c0c35f82f51dda1ba43438e8e838b113c70f875f10b63bdc1818ee71e8a384c38f8335038a11bc73882308a832b8c19e85408fff1764360852488b7116c43f46619c16387c227880e8ca3384c38f41a795121d5a002c5f30e5a001203fc5cb00fe069a19ac643066a1942196cc9b0cc2326217ac2f509ca0cb23fcc7e100f2020c43c47d380b60dd23e4ce1f105e1f22256c4e309591976253865c8b3b3854713859c8f9b113c0e441d3845a074a2b9c0470ae51f26227880c8f8b33e40154005800a07a23d9c47f1ab21f1c6b085031a8a123a04fc09f10611a1e7388e788877382c3e8843b0ca102d627f80b503e903f607e8686857b1eac15e46538f3620f2230c70301ef3d1407b43eb84f20e5a05fc3eb07da02fa0bac47d07d205d220ac5fb0f66194c49583e082eb05d4230418787b2061c246440d881a1052368c7f90add074e2aa857903a5123623e845b091902fe36880be8e0f23fc3834507886e141a3e0c463092912b61ec84ac8f531d143bc41a78102069a191c2e109be0c8a3aec7c913da20820f0cae107460782334cae1135e0a943ae86688ab7290c2ad44ad867a12dc25647a7854a0a8c41047a393562384453479593421e2e43b86268f0b3514397472385a615da200c8550801103e15184b70059022657083b501121d6a198c82f066100ce1e38033081d187e70987228803100430f4415882a06ca3bbc6d104f5050e0a1815083c32b8415184b706ce00b40f0429f95ba1a1414f47238c621c8a0e2ce5d03891dce52f8a45147108ee56e868504750d9e57082a3096e0d9a3adcae1054612dc1af474393422924457465f937e096a08bc06f00e2045a198c80d0662197a39cc4c509822bb239bc211072d150625b87a28843138c36942db8ace196211fc9a10a8108f640b8807047d063e16d818f047909062108b63084902ae05582408b3302dc2cc473584220e5a2b9c78f0ae61e32230c4610919151e42d83350a8d1c8e406865f066b0cd471347138022051222ac4e107be115211dcadd14b608ea0f9c1f30e4e343401546ed8b561aaa369c0d104e208fa0e9c1d315bd15b623f874c83632b7423581b083c307842b646d1898e0b6413c85f509c61d5a356cae1054612dc45843878a6e0e1a2e8c43703d2123a2d0cc830c9a13e227dc48f07de13ea1f9c5a10ba1045e35487e707e5045608a811711511aae4e487168d2700ac24745158a2a011a203c59515021ec2201c5391342229a029c407168e100a017c773005e014a336cd6110b905e60bc87271a1a2042054c0a915c112d626e87c7096a33da054c84515021d7405442cf8a3e0b3a0dcc4fd09fe14840dc40618c32018232fce430f4d194672187a88a8f390c2a346439c821ea205cc713017118c63898e2c8a331ab405c41c7838e3542005c1c7001502ee05d8d5089ff02ec6a944fd8176002a159c2b309f913ee15984fe89bb0acc6a741f383e613ea268c1f30a3105e60bc84fa828713740a4413d8e7e1ffa09dc13d0276050c162886b01fd08e611c8ae2889b138c226423d87ae08f2204c0650d2508165a98204806f00dc019841308110ece485884e85a3020c45d416f84e220a2008c2d1002104b603a812c828305bc0a041258b461342071c3b3024901ce03980e289431d0c250462793861b2c4cb454190d61502312c4c704d10b3e2908624837306e46a282ce8c4b0b3c0dc406d910a01b2022c0450312188616c80ce8c3305e428c444b8716112a036c54f00d918466ac847f111905060ac8140841f083c39145a99c3e389c2ce42319dce15342ab80630461034e56e80d306361c2c0a844e989d22b7204dc0cd0e721bd204cc099013515ce56f881702be189a16bc4e3113d089e16b827a836f089c0db8f1086c722a445382a506c5156e32f87188a8716ac4e189508a7f1e1457144f7918a2342268c5930f36259426843f787ee132a26bc5930f65034e29c80d2896b171c56f44838eb218421e4c263104d096e440890f067a1bb44cb41bf8026003412d81be833b0f24241819c851314dc1444371896a04ba012ca5b004907861b8836b03c1123616b84df08a911ce336862488db1fdc3f08244889b0f04068833d07350df62bc847d0fa50bfe4d7870a83a7074c0d942e3854a2292167c72f0fad0ab632884d0807b292441c803c84cf29f4329424b936e0c7a11cc573050106d6133824a82730a9417f4137916e04c2092c25309ae11b43a540b98a7e150c19a8e2a801f003c64181790d5604dc3e640b59a8a1cba015c1f309ed003e0078add02e22b7a00ac5ab1392190a007c1b5168207cc6378add0172003c3fb87e305522b7a007c1b503e631bc56e800f111e2b7a007cadf036a21b456e855b03e631bc00787450412080c00a848d06fa2a844d086d10d9600aa00ac5ab1392005413c833d069602d41718ae107a216544d7872b0d6220943c9815b01d2))))) (q (q (q (ReplayFast.packedGroup 6 0x40623885ab15ba0ecc0f8811e810b0054138865f031209e400a818909122b7405b82710cbe00bc04283d90202063423681f70e8213542d588b90dda0ecc2f087b9037614b40cc41f7823e09e4450411f95ba185c26a888111fe16ac1d9857f0e4a258c4af811f00de19ec33a84bd02da293c21a88ab153a2054004411f837614a2080c1cb04f21d1444088ff0b5627242ca83c710ae0fcc35582bf02022a1454383cf12be1fa43f881910d9a22ac1d841018c2e004444088ff0b5627241f986ab057e05445428a87079e257c2a484f70322047c3cb88ab04fe10d40fb40eb87561a6c1cd4085802a062405b82710cbe17dc13d8279048a1a6c223810101d60212044c36101120d7a017c015016e09c401782490cbe01141b8cae104aa03ac08d428395c212dc2d5811b0cee165c1d9866503e1097e56e8a4b0d0a2b8435982830c2a097a141cae105320dc41b086770113165c051402f802a122456e8a51005e00542448add14a20634342868c805f0054138865f15c2062412a83d9096e19dc04486a7050606342448add072e1d143f7811b0b2e2b841da8367096e0cec1ec85ab002a122456e802f08f215c402d82f68d030acc4c688570a850bde42b876283d7347c69081eb05ed028e56e80a30eda11e4020804710a21d8a141c0150505197e0c282090d8d190e07985310f7119062df825b1cb61c0c19880868b7f12dc12a839687fb2584185427d8aca2b743428a8107fa09f226bc4d714b616fc31646178f321f0a2fbc209069a011413c45ed95ba02fc2e185ed139109f656e81f1149609f22fac44f0c851796227885a843b3a6c1a6821c8b0311fc2378e7106060f6477b8cf702f2186427f872f0fae353470f8add072e0a0410884b71ab2207c72d86e506a21f242a5808703fe15740ee81f90352144478987750e0608a474d8e79002223fc73287cf1c4e385421b8a5108220b4468f8581091d174637587ed0606147a0bbc1f91cf205da2a8c3030aa116f623c81810f360c32144c7f70062036418640f79cca021c73c81ff045203da057cadd12e601044b680af051116de7428e8706de0ddc0ca42f795c212dc0f782f703d116064088d0c8a3f157428f43079dce0c1a291ce5d15c21bac44d8e851d0e1b9c28583730ba21422276ccf702f2186427f872f0fae382c56e81c50d0a1a32141c0b715c2138c184833d05060d340c28420888b2b741ab8a57088913a640485808883155c381825b9dce3bdc1818522802b096c2da801486f3399439441df890e077a1b5cae3092e138c443425b95c200544e18ae30bca2a8412d84b7100e16ac09e83538dde0eca17cc60f06f105de114817685a316dc16842f78e720dac35c42f39dce11dc285855711360c1a16fc3ef0f0d08060d4820083db07742744153835207e20a7c2df0c81046e57083b50eb501ee0bc83ef00c1016e1a985bd008101262128153029d00be57084b7076a0a8c1b3833b05ee0bcc17c8441005e053408d805b009201ec0f6849a86f30fec0d443079dda13b2046cae1011a0de418345bd800614dc1bf86f4829f053c1b986b88abf1984230c54b010e155c230451f83ba3c4c274c51f03f10d5e56e83570cfe1cc427445518dae06a2291c4fd0d01148678982010a3f14440d4417782ee06a2276cee709da185c28881a903f20d6c18184fc8a2f387c227854485a30b440a8434f88723a441a742179d1e085a289c7151e0513f635f855e89db1afc78144dd9cfe3a5223bce7d0aa1117e27e8522881f147c291432f89fa148210cc51f0a4107767a2851283833d1428b41a99e8a117a0b5c5970381002e0d481c70d5e345401587271a9a11443eb875f101a39f474987030d7e3c046b0874d1c26389c3e78e651cf23a3c3748eed1dfa3c541fd832f0016148429d851906a2152c2ab856106b607740b58f6e83bb0774276821883b711dc56f41d983b2076a0eac5cd0f2900fe01f81d4870f176432f43418dbe2b8a19dc40f15c10b461c38adc827f0d24356413b827e04ea047c341011d0ace19d872280fb10c4159401180fa0b42006c00d0021116e27686fa86630cc43e4443183e61372118ce1f089e382c27e847f1ab2148c3d2854509fe05f61a886110fae19841184015802a2b8a083c3d701f711f422d40bf94a216f200ac0c509c6005408380fb002a15ac00a873f1392131c1ec810715ba02fc3fc89050e56080c13485fb07ca054207dc56b0e7e272456e87e10d8229440be80fb0862241439582bd00ee0fcc412885310f510c626387f281df097478d401589c616ac403873f020e272400a89c90b56201c39f8107151209bc45f83e5008d005636f8431120a1cac3f185cb002a011c0ad879301de0542218c3d909d60844403873f0fc6172c00a84851056222215ec86d057a05421f2c8070b9600521cacd1f1a4207bc0f58738857b0a1c309425d88ba159c3fe42319e8a3a6c7388230820f041c16b8ae0820f138c08341d395c2023441d83790d31041e083856b15c20e9c19e80c5072a272c1ec84b70cee1ea4083886d0b96201c2d587ab002a17bc0ae8397057a074c148421d9c160712083cadd0d82041c1a241e1893222f41428431112d041e2768ae107b2150436f8a890f520cf425b8397074e03142fb86fb072a272c2e588070f56087411a822d0bde005408383e50521) (ReplayFast.packedGroup 6 0xedc686825719ee071c35786110fae2b84062820b04121c6c78d833d043a0c940e681eb0f0d047e1ec877882372b8419e8325098a0f642578015018a0b1c10582090e363c6c6a28d8319ee1abc05d86110fae08740e681791906212c2cc819503de1e1c686409d9c3e0272075c5ab1d0a3a1c49f893d12de18e402383cd0a9215e202dc7f70d0a2b84062820b04121c6c78d8745074e0cf4272830910da27240e5805b006a287c1e882890b7a084444c40d9800e00540b880c509ca2b841848453031206140c6805b0b7d02762ef809080cf21b417587b900ce00c406c82890f3a1e5c02385ff14ca297c18589690569016e72e8e1f089e382c6c18cf70d5e351405d832f0f4a15141a88add15c20e9c19e80c509ca0c2474d8ef71ce21d14101820b039618442b780350fae198423b805b15ba2944342868c80b73b9c18184b70aae1574016836106be165c0ee81f9035214443f786cf1e26016c3ba80639d0e018a026cef70ac207742a881f8805f3c4c73c81c10dd607e477682f8800f001c01788ff009a1b8a042c5650f7209f2017c04d000e11bc0178c830c32387c73880151b063a6c27180c501d6351405d808509521fdc1288cf702f20b3c3978d4d0fae145c04e802f1906186400a8d450176360c27180c5010a12a41288cf702f20b3c39787d70a2e353400380eb1d3601342378e1f1ce2062c0c6818503123c6c3bb827b103e21c434d882f0bca152c08d815704a21fdc359852d023d046e77385570c81027616386c7103e20bc2f2854b013a031427186851502292c2b2858d00de07c41c58149078605840c78226813b3b9c1ec85570ef2123472d8f1b0662021c381825a810b00bc00384e301d611bc6418e71080e0272026c01509ca021456e81710fba0314272808515ba0054003802f01d600444e4820d011200540b882510e1a083410582090e8a135447f84e50d2a01342d589950d3616540b786710c0a155402385750da21a943c9827900020f3c0a480e10ecd03ae00a8add04a205c442c80c50fba0d2438682090d36204c2aa82c8810b139400a8085027e05343ee80ea820316ac1d987b9020103ae0178c830c32139400a8d8301d6021467b8179037204fc0a686c704d613fc30887d70a2e356400384d511fe0f641818ee70b5611fc77b846f1392387c7388995091a1de46a2816f1e36396c6a68d0d06a2207c408854b02360cc43a080870bc207fc4ac855d0922077424781f9086e06a42ce8378829b3b9c0178c830c3200546c1817119ee05e40dc818b1e36062459b8185031a001c062827908da351428b8580827f03ac0038745023700444ca85950fde1b3c1c286290a660302075c08507b20c0c77384e51dee001c237802f1906186470f8e71002a360c74d80c51a8a02ec04e84a904a233dc0bc82cf0e5e35343eb851701d600bc6418619002a351405d8d8309ca0314738800708de021404e84a904a233dc0bc82cf0e5e1f5c28b8d4d1d360c0c7738ef71c3e062c0c281891e361ddc40f882f0bca152c2ab855d0b7e396c19880870e061dd4789851106b606a40fc40eb891a0b1c78d881f105e17942a585570aba1de472d8331010e1c0c3ba8f130a220d6c0d481f8813b186400a8d450176086474d83031dce3bdc6c18203069a184419e81870fae396c78d82130a2e0d442a585570aba07740fc81a90a223c4c3ba8703010e1f240e6817919ee171c686878681233bdc7388331010e1c0c1178e651cf21742042c407000f138c0034059813a122c24f4055910618e2022ca9d14ca1faa003c015010a2b8419e8015018a0ed40038585008a12dc151813f06ce0f64048820900b203ac1db825108d60154139842680b3011400383d915c20cf408d8597002a12dc37783b506ce04fc15180c50b0a066410480eb14a2015402c824904e612bc0d64091896e0cf41cb408595ba0edc13981ae80b308243a280850b560ecc0f887f706e2028c0aa83b8808b00540628007058e066401780450fba0edc02687450412082c40b869b029a01640f880010d4a155416440598112205c0ba85ab110227243ec838b15322a744ca898d07961d943028a850cd501160cc8015018a001c570833d005e01640038199005e011202cc4a90e6a08f402c85cd012105362c48664811327242f1854f02dd014e0ee8e6502ed011600a80c504122b8419e820b01d61d145258685058e16142d583b5139212dc151836707b20c9425786ef00aa0a0c262804508c61fdc3a5870d0e7206f40ae88670b0e11d4212804105ed001e570833d018a16ac0cc8881076a27240c5818d02e206140c48007002a06240b8818d15c20cf406281991496014c570833d0b561d1410581cb0ade1fbc12f405389521cd412c861500b1001e25b82a3027e0d9c1ec86ef0d361a9c0758a510aee1a0402a88570ee628e44a98a6512da25cc1bb83250b7e13142098745044206b40298007029a2bbc3f880888333138c570833d069a12dc1cb40918c121d92037cadd139201bc038854f0d8602440b7402f89c600ba08fc56503e21f6205bc7b9029203943c94085921a1692022cadd0d0a292c044402f802a09c432f802f008a09e2017c015091202dc138802f010a09243fb86c70bee01143a2801107b2220456e861708e2072c00081f1023e0f3c2fd8151078e152442b82870af1)) (q (ReplayFast.packedGroup 6 0x25cc4b68041051611e202cc2eb15ba294402885b103e1014656e86850d19007e003886d1392005402880c5015e122410688170b56007c1e888e50916281c305401f800e014400f899b11fe139400a80c5015e05c4163820d102e02240e8874508e202c41ec83031dce11bc738844f1c3e382c6c18489190618646a280bb065e1e942a286110fae1d7c42d854b0416082454e8a991dee01645448a850166003c2ef85f5010e07fc2ae83031dee09741a08f1b1cb6014a059ca5100ba1fa4370836c816321b45408a49108a17041c585fd01fa0f82057c00700a22b7400f801511fe031427283d9015e007c028800715ba0f643a288ff0fde0172057c4a90fee01743a0801511fe031427284a90fee135456e8a51153a2a644e48995015e2b74436818d030a06242be827911420402057c6c7011205bc3dc85e1057e03d45148356814721b42d7405180a22b8427283d90ef1014600f898d002a0144244825102e22b8400f89c907b212dc05140598b56230c2694051803e263457084b707b201640038015003e13944e480af15ba1d1443689c900a2287c1e88ae1096e0f642d58a9d153213944ca833d068212bc33b84c5076615fc46181f1008e05ac137869910020dbc45181690329014658b821f0fee2b8425b83d915ba29443a285ab153a2a64272886d1392260c19e83410bb619dc2bf88c312a2014402382a504de22b409d8801058a22cc17e812700620a42057c5990147080c3a285ab09ca03144ca833d0e1a19dc3024059802a082c1048ae1003e13940c68b37031208cc35382550ade12dc14e867700a30d8456e8a5104061d142d58ae1153a2a644c683a70afe0d7c4b980af12da165c3cc867f0b0e028c3c68801051603b407885f0803f007c1ec83031dce014423780151a8a031474d84e51dee001c2278e0b1c3e39c46c1847f00b20b1c6ac840f0f4a15140588e1f000e113c70580151b0611fc6a284e5018a01641638d59081e1e942a2801f07b2082410580b30b8e122412e8c831e36186405d86110fae02aa059c0150416082470f8007089e382c6c1847f1a8a13940628059058e356420787a50a8a161400f83d900a23a6c67b86af017618443eb806f120a12bc0598add1202240c0f8874510da1fdc05f808e816716641248c8304e605e40e681c51e3611f42b383910e8e0e8422c40b18da61f746418cf70ef218640bc8e5b01761cbc6a683510fae207c2a586610bbe155c0438e650aba1c0c73c87750dd63c4c776860f07f6019a055ce9b038a07343c38d0c811f2944436859510d20bfc48b867280df001c56e874507b21fbc02e40678382054a02ec9c90e5629442d5886d0c2e0af42c985b307e61e6c09289650bf6193c156876d15122a14543885714fe1efc162810b14be182c21986d509b501661ec8051002a03142728007031a05c40c28b3703122b7413c805d0b561d140e5800100b10176254846d11421bb4429805b120601cc1c1405b8dda214c56e886d017e29444e485b30e4a190c2f6405995ba01b4039838304c60c4a00fc007149201445408015018a139443689c90b56016c02c8015041608243a28e1f000e113c7058d8308fe351427280c500b60b1c6ac840f0f4a1514028846f1d3639c404785c709120944641870d0c3202ec30887d70ebe216c2a5806700de2a044368915123e1704059857b079a237c47188e1003e03043b48a85150e0172037ce5b00de3c6c1f4825c80df11bc058800f0139019e0288007002a1394062805b011e0944386874510da0f6400d833d0151016636987dd09521b1c11e80ab15ba1fdc390805900de021403380831226135a058c745150211bc0588845149221b41428415122a1b8423340b19cb602740e687871a19023e43685ad15b9016e003805110da05c42d68adc80a31394570811f1c3e001c2278e0b002a360c27280c501b20b1c23f8d451ab2103c3d2854515c2397443687450412082c38d8f1b027e2b8400a80c50416082438d8f1b0e8a397470f8007089e382c6c184e501b20b1c23f8d451ab2103c3d2854506a20cf474d886d1ce205345708015018a082c104871b1e361d1472e8e1f000e113c7058d8309ca0364163847f1a8a356420787a50a8a0d4419e8e9b10da39c402885c7091209441068c830e1a186405d86110fae198423b83d9003603ac04e81cd0f0e3432028c00714922b8400a80c50416082438d8f1b0e8a397470f844f1c16360c27280d9058e11fc6a28d59081e1e942a283510b563a6c43689c91ce233dc35780bb0c221f5c330847702ae01441388c8302f207342ef80911d0a3a1c49f893d12de18e42768047143e13da028ce711cba387c2278e0b1b0611fc6a28d59081e1e942a2835119ee1abc05d86110fae198423b868514922b84062820b04121c6c78d8745074e0cf427283091d3621b44e482430fee016c0aa802302c21af450f8d0d06ea0f4414485bd0422165c058808f06be052402888530d2e237c35b8787039a177c04884990e6618f20b0c68514921a320abc2eb02ae16c40f841578d0a2924346414d95ba33e4007848904a208343578c830e1a02ec0bc861103ea198423b83d9003603ac04e413f827e046c2e38489041a320c075861904621e1c686413f95c212dc2728015018a0b1c19e86ef07b21d142d58d451b06006c0e988170e1a) (ReplayFast.packedGroup 6 0x5416b8ae1018a138c243801b0952093c01a82c70d8e09cc2d5800906960c7c00f86ed0f6a215c0af884904810026003801505ae2b842378e711cb6360c6a284e3018a006c254825119ee1abc05d8035058e18443eb821904261b4c64181791a9a207c05c83510a961b1c1398817049e095c4e48e9b1dee1cac004801509c6031401a801b0d8e09cc254824f04ae001c243800d059a0eac3a8827b07260fb40ac831d037a1092004ce0b0c3e021c381822f00123b9c1ec83030eea13f478980670a223c6c17084570ea21ce4217400984a22b7452885ab0fee27240048084806b006c00a84e3018a12a41288add000e06140c48279063e0eac52882d715c21fdc436818d017e092c4e485ab003e016c37688bf120222d4023839701fe182c10889190a621ee40c8401f89c62a243ab401b9392001c00a82d715c2031427184870e8a080c25f87510b56007c2c2803507b2006c1a58761095e0c7c0cb83bf063a0ebc424810b084a2a240af815d117e1e3428e881703b61e6415e8adc80370f6400a84e3000e007c43684bf04121d14062804307b200542718007003e00d443685ab04121d144e482d715c2031452880a300ba1fdc3f487f104861c3402a801b150a2a1c2f586fe80872b74021825104f21c3400d4035897e082406284e3001a09ea00fc007097e082c10482d715c20314271848702e206243538add04f609e42b782b105ba21b412582a501fe22d43768a8907ee19da004c54f0a6218dc04b8258800f00540048171000e13841028658800f014403188ff1cba387c003844f1c1600546c1890f006a0f6457084b70956131c23f80090912320c30c8d5908be1e942a283510b562a24773890b121a09440b885c7003e21b47388f1b018a083438680890c561b2c3dc80e501d60f74686854b19f2066c40884ff0f0a1f1c3eb881f0cc2177c0438e6503fe39e4114825a806b001c00f800900a2018c524890f1216243400a8251091221b44e484e3018a0edc2b5898f130212a440b808902de189c3a2838b0b56152433e806f0d1e02542ff83c30f3618041b283e9006901be3a283210ca617fa031c051003e12e202cc98507a5014600a80090912320c30c81710b8e3bdc003886d089e382c70f8e711b063a6c27183b70fba15ac6a287450412082c6ac80bb08fe0cbc44687a50fae15143af885b00a233e400785df0bea11dc02c80eb010e1c0c1178d0d1022123c21b85091cce39e437587ed00c63c6c1f4825c80c7138c0264059800e113c70f8e0b002a360c0048489190618646a280bb065e1e942a2856b08fe356444687d709c605c43ee820b0412171c02c8009002a21b427181710fba0edc40b874507b2006c19e80a880b3018c0554051800e113c70f8e0b002a360c0048489190618646a280bb065e1e942a2856b08fe356444687d70ebe216c27181710fba1d141db85c710da39c402c80eb0a9601441058209018a138c74d8ae11cba1c6c78d8d0d0f0e073404e4059800e294400a80090ad616ac27181710fba1d141db8817003e21b44e4806f0836028c39580c7008e2a14543805917120f6402e406f8e8a138c4368ae1067a0f6400d406387b203ba02cc4bd02da0b14370860a8013007c56e886d00120164486890b03e2263c4c0857d00e6189a02cc009003e12e201ac3cf0ecd002670f8007089e382c00a8d8319ee1abc6a280bb065e1e942a280c509c63a6c77b8e71001211bc01a8ee706060f6402c8063002a0314271805909521fdc01a83d9000e00242378e1f089e382c6c18cf70d5e351405d832f0f4a15140c5818d030a062478d82791142016c22187791cb605f2031c6d3058e1de464186111cb605e43eb83510cc235342a58087103e155c38185df0aba1dd47328f131cf21bac776860f07f6019a02cc009000e2b743a2806f00a3028c3f7808e806b002456e800710da16b2004c4e315c202c400a84e315c20cf470f8007089e382c6c18cf70d5e351405d832f0f4a151472e8351018a3a6c56e801f1ce21d1410182090416184438d87d71e3619846868477006a01647388e1f000e113c70580151b0633dc3578d4501760cbc3d285451cba0d4410186110fae198423b8add15c2031410582090e36343478d84e31d3621b400485490e5a23942bc8787127a0734743809c80130f6400f84e315c20cf425b83410cee014440a8a650011014656e8015000e21b45288d4500a2060c3428d0d1b0633dc35780bb040618443eb87450b56272403184c5018a16147388e1f089e382c6c186af1a8a02ec19787a50a8a39741a8866108ee2b8410582090e363c6c3a2833d09c63a6c400870d0fee095c05781cd013a3a1474384990b6e25cc4b682671121018e13785ef0b0e1e5c023862d061a21444208a5f1432254c08e811913fd00d67738557043a046c0e680350e5a1e1a01acae1096e3c6c1d3833d018a138c1848e9b10da39c40c682b714ca096c01a806281630f643bc40af8d5e05e43c38c8303de212c39c4059803e001c56e8ae1002a031410582090e36343478d8d8319ee1abc6a280bb040618443eb8745067a16ac70f844f1c160cbc3d2854509c621b402c83d9096e006c33b8815107602bc3968787039a0872057cae1067a138c25b80c50416082438d8745074e0c2456e886d023600d60c686a70ee600d41af83610b2e))) (q (q (ReplayFast.packedGroup 6 0x12b426383d904d212942218469106e1d241cc87a08037006c56e80c71035006e0638097018e00543b88c6f1c1611bc2718c830c9a206c67c847f1d3639c400d8e5b01523b9c26881f309fe0cbc21884510a76360c3eb851906a23bdc44583031a8a3c6c230807d00c5006e2718051096e0cf42f4821b0ded005600a80c7012d0056063801b09c6005200dc88b15ba206a00ac0c701de00542508f1b003616544d787e30f5e1cfc4d78595100e16ac072883712020f64234877909de1ac4137401b9c16356463784d108fe117c2cd8cf903e613fc308853b15ba2b7c2e38d0d00561f1c336851908de3b9c6c18171103e1b4c70985010c62151c3e8843b1d360f6418187791ce2396c0438e650e06006a00ac5cb1e363a6c07780c701e2382c6ac8c6f09a211fc22f8adf1a1a002427f86110a76360c3eb85190b9e17a42e382711a8a01ac6a6848f1036207c21b8cf91c261f4402c86310a8e0cd4733801481e32b7440d40ef89c602a419e84b7072d031656e81f10a49030656e80c1018903ae56e81f1018903960cf834481b72b7429c87ef047600f40f840d98eb2162432a40cf82a2163c16140c789c62b8419e84b7072d03162f38adc818314e432a803d0b1207c200dce79003502fe286880a817b200c26e40b79ce211da00dc54d0dd6155c00d40b398de320c03584fa8163191c31d4085877a0212057c0d70dfa09e414940ab8a721832052c2e109ce0d52051c87714a2100a050cadd0fce1ffa04fc171059a019406b862e812f17343de409590ea0a9a047c1a1019d023605d832e811703441e08354810b0e741cd406f90a6257202ccc6f19060162035cc6f0b41018e3a6861e803b3bb42898ef700390176528886880b7138c3f240598c9a07f2005cef70015015670f87cc80a3035406b8710809f2b8c19e83968007000c571404983c609c43e9404389ce196201ac82f0bc900c60f883c2803b153437585571dda158477e8f1503d9006e27e8eed03ba144c290400b836e002a00acee708de15344028440801b3b9c2a6822903fe096a004c2df03e5001e25b85d68007138c00e8003002a1f7456e80c50952003400484d511fe001c1ec801b1512228416588c104d20d1c1a4803104f21bfc3898155009e267c43b8a51082200d43dd88a48037005400180c50952095c00e87dd15ba1b1c132827304e209ac40b85ab0012003447f89c3000e121c3da87170afe057c42b8967048210b42158849021e06f41dd869f02ce0ccc43b8a511336182c07f801b01161eea018c15907aa0fe4211401d8312061400183d90b22000c0c2818907b2007413c88a0803f155c17a401d830a062413c801500060314254824f04ae2cdc0b88add08da00342d5800913861c5c42b88ff118615fc2d9818d09aa001c243887714a20b4400e80bf04ea170c33f80f30e82126c2988149051e03b4084862b0c06205454c8444803b0f641d582cd07360efc1dd81bd0852130439c832b0f8100661fd8066801b000c57083d90ef1000e0038209003200c400a801904a21224004801f0006266c47f80070416003443b85ab0e8a270c24380c5092e0edc38687b70ade0ac416e82a5003a01545448677083e0d740af832103f500c624b8278803b1194245809f0142130a00dc8170b561c5c2d980550b0e11941e940198012007c00184d5000e00342d5801b07b21274431820915ba29444cd88770e8a121c06284bf04f21bfc00c8155009e0abc30588a502c60a1c41b85c302921fdc347870d0641006e0048745002a007c003800d10ee000c56e8a5109aa0f6400d899b11fe16ac4e180c5097e161400e83cf0cee12bc2fd81290966010c2cc8031050e184c0a84043806a090c3868273009206f43c0832109e6054200ec015018a0024006801f0006080c26a8add07b2294447f88770e8a270c2d9857f003a00542cc87f700b9007602182490fee170c06d8275003a07c405f404980d60eec2ee403595ba294409487f7006205441b480bf106e07c200dc99b11fe270c00d400395c2000c1b5800680072b8419e80150416001c104803505ca007c0068add14a22b8425b83d9001221dc2d58745090e1bbc0a780bd039605540328701000600fc027890d12161b2c0f8867b0ab2128c3fb873b0fea18e40238115021a1d8a01acae1067a2b84003803500ca0f6c0e54035802a080c57084b70dde001c0068add14a216ac0048003121a242c0f88035102e18ac485890d10ee221c4c6898f130205541ee80e50f1500d606284bf110e09243fb855880072b8425b86ef003e001c56e8a51001221dc2d587451386121c024800904062b8425b86ef1186001c00685ab0e8a121c138875302be1e341d38047000600d2024c049102e0154001853708ca00d45868362809300241018ae1096e1bbc4618007001a16ac3a284870ea6057c3c6804700060e9c01a4043902e16ac4e1854300aa18142c385ef08ca016201acae107b212dc33b85430afe215c046837f0091007e104800704161c4c1a38292803712dc33b857f0b66249c49289290d9a0292006c20b0d4e00040c4856f02e22b7410185ab04121d140048007097e09e416e82a505261c3c570887714a223fc26a899b0a561d5418c88a501fe07ec4b181490f32170c33f812d0d1e1fa43f886d9016e1e3425d8815079e04842824009800e) (ReplayFast.packedGroup 6 0x2b7c0ce80e680e72b7c0b884bf00d209c40498375011e072a01ec03d15ba14e404c807319ee360c0058ae3040631bc2688d45017618443eb8e0b1cba2b7c6868009039a187c5708e1308fe356406784370fa2399405e808d0f4a14641a88f1b067a12fc0328e9b0e06031415d80c10caa39c42c785891cf20bcc24180590be60a1a032cadd14a21fbc29c800b040616ac3a2806105da0c5c25b86ef0f1900fe07686f0807b002c5718ae10b560cf425f80ef00162b8c101820b04122b7c25f80a5007a2b8419e84b70dde270c43b89a102e216ac1ec8341090e1c3c25784c503961974032870103be037401f87890cf20a8409c802c81df12dc37780c506aa0e441df80e7897e0cf456f817107b2121c38784af03960a84032803e818b2b8c570800b04120f6c37e40a595c20f6c37e403d95c62b7c0058209040612fc0528ae1067a121c387803d0395029657083db0df900f652485cd0cde1b2443b89a100161d140aa80650c6a0ca4239803d0226229c0a480dd070a011c5438a850cc61a3c53e89f102461722045c4a701150266073807315c62b8425b8add0b5602940398add0fde1b242e68061018a026403881d4814b0cf437780f114a214e4005820904160b945a081450dfa055405282bb061e272c2c488610292041407740fd80e62b743f785d3018903d61a1870e81e30f6c57040ef82062542073cae30016082410582e51682036206ec00b0e8a173433785ab0ae5036622e83d708f5019e0ee851100ce217c10040cf9a1a2b7c32680b2818f171c3494093890e0b7415882a50125013605e80b70e0608bc77b80bf0fda0132049c3271041020e2ca878280c3173433789a110ee033a005c00b15c5013e03087c71b0615b40c98cf70037171c07740158b1e1914049400b87b2002c56f801509ca006c041800b15be005427283d91ce23c6c078801b8016006c00a84e5063605043bc8ae10b2a26bc39f804f069209e425380650fc60b0c0a38634809f013c0e74027804e04da00dc0c700360cf415540d38fc6207456e807301b2034a065c06902e21a2410a401b818e002c00a84e515c2006a028cadd0a721f8c4d785d501ce0142063c01509ca031c1ec8778818f005400587cb0fb6139457089af09261f8c2ca87af018e084457089af00161f8c2ca87af002a139403f85b9120a0e5a063cae1135e165439f80c7008e054406e80cb09921e3c1a581a6818f2b844d7859504c22ea43be409994621d3a029ccf90871010e2c785a30c3a037441d400b80a6002c56e833f15c2206a005cadf00a60054272800b067e010c04c83890e6d026600a8a9d153228c4570859508ba26840bf84e5131a146c31f883708aa149c1c687050131002e029817f0016108456f400b95be014c19f8e5b064631bc32685c71906360c570881b19f2005427280c71dce382c70f8d0d0326177c732846f089e3a6c34382db1a8a39c41a482071cf23564375847f1dda002a029c05315ba005427283d90ef22b8440d40cf8a721fbc38580ce80a7014c56f809582e21082029cef7002a139404a80f515c2206c67c83030c9a320c78d8d8318de2b7c68685c7032635142278c6f09a2193456f807b09fe0b3c705872f0fae1464709863110b611fc738801509ca2b8472d80a908de206c008861f1dce152c0438cf903fe1f7c2ae850700a503d625b833d072d025604a8ade81bf382c5708e5b015211bc30f8ee708c102566c18e0b18de1344641864d00f613fc19787a51d363c6c00a84e506060f6404a87791a8a3b9c5708e5b1ce21cbc237881b0fae33e428c807d06a215b430f8ef708c10266570859504c22b842ca886d0f72037c3b480f90ce61e5c2ad877a809f0844415401589c6005402780f501072b7c19f8ae10baa020c436809915bd020e19f8ae10b2a1f8c39f858b00a2020c03c8659028219cc174821107d5026619f8ae10b161cfc2ea89af0b2a02a41ef87e300a2117432c814105d209e40e782110cd2121420282870ef610cc50584d90132102a07ac0151e3639c402780f187b21de45708595135e2b7c63784d11a1a002427f832f1dee396c23780a91dce16d474d80f1069613d42ea83030fc6113c70f8e0b08fe1cfc2c580510b8e03cc228853b0a8a0d4423086610cda217426382691a8a1214415803b057a1f12079cadf18de134468680091a8a3532078c303089e387c7058785050214ec6a285451a9a0d44336855e81df351401d404f89c603bc0278add103503be57084b7067a0e5a027c04f15be05fc1ef84e108ba196c0a082e705d21b6c19f842104f214fc3828ae110321c2454485950a92153c376821110a621443dc8672809f138c07784b7009d03be73880151e3602547738d83089e387c7058c6f09a22b8472d846f01de1dc4641864d1036025c67c8e9b03e610c427f8451065e14ec3eb85450cc20d4423b80870aae1c0c12d40ef95c2138c00a80951b0603bc06885e904e22b7a077ce1f089e382c23f8c6f09a2356422f87a50a8a3c6c641864d1036025c686819b09f212d474d84ff0c22207c33681c4818f0cfc054409587b2138c3bc80a8809305c40244063908a2a0433e868307920542028cadd0a7201cc52880950291006e26383d9068209a42ea87e3135e16542218359106e1d241cc87a0802b006c063801509c617543f189af0b2a)) (q (ReplayFast.packedGroup 6 0xffc1a7882d060d00761ec81710f321fbc52886cf0cfe0f8c30b876b0b2e0a945708211019a0cf41a0835f098a0e042b181a28033382c00f8e1f1b06002c571820318de13446a280bb0c221f5c3af8adf1a1a00240e685df1c260cd43a280170d16397473280bd168239c473c844f011a1e942a2885b016e3bdc0b2847f1ab21c0c048822f00ea04c4291804900d5005e00f844f1c3e360c7058c6f09a2002c5718d45011a1e942a28203017618443eb875f10b611fc6ac820904162d0443680251dce005c56e8cf70a7229440f981cd1c26177c19a801900161d1400b8add0fde1214528886d0a721e8c00e89af024a017453f8a7b05aa195c48b8aef150e010a00ec00b15c61d1400b8add0fde080c705801f1c3e360c63784d11a8a02ec30887d70ebe33dc0f981cd0bbe384c19a844f011a1e942a2885b00ee12642a68485042200947738b4115c2397419e8e650dde02f40ff801d1d361c0c0174019850e20fc05188a9114e2b8472e8e9b054a26dc25b80b7067a39942ab802d017a1c7400287031dee13f43ba8f13038a00bc00c8f1b093239c43078567065a39e4776838f1a1a320c1a7402f9dee0c0c2ae87751ce200ba00ec0170d9203f448585a300ee005c56e8a510fde14e44d089bf0d9203f415c806e802f005c237801f089e387c6c18e0b18de13440058ae31a8a02343d28545040602ec30887d70ebe216c00e828700b2003c2ef8e13066a153467c80251dce11fc6ac820904162d040298f1b08de3bdc045850900e501860058ae3040611fc6ac8d451b06007c2278e1f1c1631bc2874017803e113c70f8d831c1631bc268800b15c6351404687a50a8a080c05d86110fae009400b8e9b1682082c10480531e3603cc40f81c4802f007c571800b1682082c104801d15c2014c78d844f1c3e360c7058c6f09a2351404687a50a8a080c05d86110fae1d7c42d8e5d0cc202dc25b8287004a3b9c436847f1ab226840518ef719f2003c1ec80170bbe022c284843700e1007600e879b02b5014e16d8ade803b00940318f1b003e360c0058ae3040631bc2688d45017618443eb8e5d089e387c705808d0f4a15145a08adf01e6171c40f85df1cca0074029800b0e8a2b8c101879b0b462b8425b833d0dde1e342c780690fee1db407089a10d921b141d9814880a73a6c0e2401d803e113c70f8d831c1631bc268800b15c6351404687a50a8a080c05d86110fae1d7c42d8661016e009477380bd03fe343404083f500ee126423f8d591682320c06784370a12143400e82291d360c1c0308053042d018e0058ae30412082c5a082db15bd009600587451492009404b8845107e14bc540859500ee02043cd80630ecd025e00f844f1c3e360c7058c6f09a2002c5718d45011a1e942a28203017618443eb875f10b602a472e8661016e12dc524886d0412082c5a08745012e002c5718e5d0e8a01dc040808f09320fd43fb809900162b8c104820b16820b6c56f409980d23c6c00f8d8300162b8c1018c6f09a2351405d86110fae19843a2808f0fde003c2ef8e65017a33e42278e1f1c1602343d285450ebe216c05b847f1ab22d0464187fb15be343428685c7087208a410b822f1dee01d204bc287115e1d0c3d38821136e3a6c4fe89fb067a0d7c56f80f30b2e0b6c40f87671e361e7c0a5809c804b2b8c05484b7149221b4005874515ba14e43f78685011e18f419e8287115e009405387a7104213c44fd85f90f6101a60688068803b02f4381850d017e0072047c58f0d4101d63f683030a3d01ce21b807195be3434063406985522b7a02cc86d015500f656e8adf0b8e34343268c8319f2360c6378d45041d00562cf8014803f007c01e8add1035007e571800b1682007c2e5800b003e2b8c56f8059003e00f441940599ce23a6c7058c6f09a2351404682030176184429d80f30cda146401e84bf0412082c4d7859b0d6a003c03a8e130c62151c07a8ef70606016478d80de80b30b9406c401f8016007c1018ae2803f00f423780731d36002c57184bf1b062b7c63784d11a1a002427f86110fae07347058e130c620cbc3d285190a8e35141048b4108fe35640388f1b02e2171c047801f04e2034403480cb049206841ba401f9dce343470580cf103610dc67c87d1087601642a6801e81271534045408f84122d0405483db067a0d0437e831f151213142d580e680eb12fc10486fd0e7a072a039c00b007a01c457188771b062b7c63784d11a1a002427f86110fae07347058e130c620cbc3d285190a8e35145a0847f1ab23c6c2e38595135e1d1477b846f1036173404b8cf90b762a7454c802b091e10dc3e8843b0a9a01d4773808b00b209c406882a90c6601cc3118a430c96192438c408b8606399c40281ff0aba07740fc81a90a223c4c3ba82291ce239e203ac595150215ec383407195be12040b8800b15c6082c10482e508ba115201ec03d00162d04571403d807a01c4571800b0b9608dc25f82bb01a501c601e8adf15c22b8c19e807100161d1411b8235045a12fc2e58355087e272c1df88070b5621941ba875309621bbc0ae4071807a21dc4d080658d922a8407280750d922a842ec80e500e2189a00bc6e7117a126400b853502660dfc52982e3019900f60058ae315c20824105803d01160cf40328ae315c20cf400584b70dde00f42d584bf089a) (q (ReplayFast.packedGroup 6 0xc94257841d0b8900063648add002e0e2c5258685006e26340198745011e21cc000818900be18841ba853d0d66127c35e80308003082c3a28add07460cf40e5856f00020acc0a4867510ae04b444e804106cd00de56e86851496005c364838b15be09c4068863315c6001430180ad08421d14047803700be18841ba81b30a7a057c24f828d006100de57181cb000203aa01ac05b05b20b4c0e58033867a12dc1cb40318e761ccc0a1402f90ae2b7c0b88271165e10640ec84b10955004e5718005001200ac19e802f00620014571800915be2a840b88173009216d436483a3067a21b4009856f006608240e5869b00020a540cf837d06762252019cadf000a05cc009800900561c42018cadf0d922a840028ae315ba005c22583e901f500be02d82d905a612dc351401395c62b7c0028009005605cc009820b0b7d00ae2718ae2804b08a477b821700e9008e5708a81120e199a004cae309c60022007c99f0b2a04d431187af058100265718ae1001e101c1ec83031dce00bc47f8e9b0696351456f8c6f09a234340048d4d01761cbc2378e5b1dee00140688107088e39c478d83c11c3e00cc57088ff15c60d2c00284470782387c1de840715be041c78d8e7107b20c0c77387ef1d3624045d48d4518de1344686800901761cbc237808d0b2a396c77b80230e7e001422383bd078a2b7c1388ae315c2101c1ec84af0fde16540b9846b006205c45708407000a11ac39f8447077a0f141388ae307b21fbc2ca8397036a112410884b3075a06f40d28823099e11d420284950dba1aa41778400804733dc01580250406082c10481f50d36084c28b838f0f5a0d441d4811708c2008c198886f072a1eca019cd83059e1f5c28b835108c20cc40e68443103d00965708ae30fde0d2c2ca83970422133c2ea8262801f31bc2688d4501762b7c68680090e5e023423f8d4d19f200ac56e85c7007621741098ae315c200bc47f800502ea3c6c74d834b08de396c06884471ce20f0470f851706a2152c01a800515c639c4570846f088e0f0456e81751e363a6c72d8ef7004a003c3e480a90065009639f800515c62b842ca8024806b360c136800d1ab201c421b8e150b520242019cee706061182017c02f15c2206a018c1cb005a0a6c1e380330966101420b85c4805f2b8c0178ae10b6a2b7456f809501a209c4319800500620844540802c80631d14570899f0b2a03e413b87af0b9900be5718add15be00140ba8f1b18de13446a280bb1a1a0024397808d08fe35342e38cf9005600ec42e82131cb600c4007820b041202e434d8351005e1f247388ae108de3a6c77b830308c202a4773403195be2b84068827115ba165457180050bd21cfc012cadd04e205c42248253036a0f642358687004a04ac2578397078a0ef43038211075a06f40d88475092a0bc417d838e805f00e413c8214805b11ac1ec8173004a072c2758037078d00960b9868704f1002e54f800a80472b8426782630d39008606a81be802f2b743f78016803f292c018401d80f62b7a006cd830019006e70f803480332b7c686804e802f1b0c37c400d803615b2005c9c709d10016002800b04062b8a002c00501523b9c0068ae108de396c571847f18de13446ac845f003e002c70585b51d360c0c56f8d0d1dee002427f8611016a14ec28c866106a215342ab855d002e3c6c0338f130eea1c0c7388086802f00140068ae100a2117457183df09be002c56f87fd05d20b9c0e5400595c6002c5a0800d0016007c571833d002e3c6c4368adf18de1344686800908fe02d47058d5908be13fc308853b0a32006456e829f00a20c6c5288cf70056028474d807f096e14e470582870f4e229c4db802d000a1ecc0e240199c1611fc63784d11ab2117c56f8d0d001213fc308853b00162b8c05a8519003e005c78d800d003a201c19e87e30e8a382c0108e9b038a006400787990a721b04528867f007e1e4200ccee7096e113c7058e1f0ebe216c43687451dee071418183d9001e19dc7388a510bde078441f801880431764550813d121608fa00ecae30016003419e8325151200743a287aa803b003400b8ae3096e002c19e8553149221b43f18287107e1d74524886d0e8a0a1c0618821136e26d44d582a511560d7c2cb81808033118472e8660802f2b8c26f801715ba2b8c1f4800d067a12dc33b800b10da028418d86c114a22b7429c833d0fc608dc10582090ace272418883910602176c1bd83a4802f2b8c56f800b0cb20ba417381ca801b002c5718203002e1e6403c801f089e387c6c18e0b18de13446a2808d0f4a151405d86110fae1d7c42d8b410e8a21b400c8add19ee14e43f78a510d9e17cc33f81f30e9e185c17685890c7a073456f8d0d030607c45708e5d0f22079c2ef800110a61984732881706ea072c05e805700460084204805f026e0aec5128a1f00c2036c78d800c8033002c3a2801f15c62d04101820b0412005c56f82db1e36382c70f8d8318de13446a280bb0c221f5c3af8d0d001207342ef8e13066a171c0b2844f011a1e942a2885b08fe356477b801d00161d145718b410406082c104801715be0b6c78d87990152198c52484b7067a27ec37780191d361b241f881d70d1e1e342d5401d9dce071474d801d19f201c421b85091cce024c23781311cba012405b80bd0a1a320c73881ff0c9a) (ReplayFast.packedGroup 6 0x40018ade80030024002800115c6002c30d8007001a002c0008ae315be003c3a2820b04120014571861b0fde0a8c25b85cd0b560e8c19e80af0dde0a5c29e84f10c8e020c1af83670b2e0b0c3678981008220ea007c00900162b8c1ec8778800f0b3419e86f30042035c0e58006801b2b8c005833d000a2b74000861b00122b7c04f84b70d45002e57080a90b2a16ac40d8ae307b22b7c0048001000a2b743438171013e02bc13c8293047214fc0e586a315121c1411e82110c5604d40bd80e901c2070a004c4e315c500060008adf020e0012003c00715c500060008c830c9a31bc68684f915be2b8c23f80091a8a003c3a685031b0613ec6ac820300160cf4155400b8406131c39f83e50fc616ac4e484e315c216541ec844304d20ff4339400980022724571800909c611fc74d8c6f09a2320c326801d09fe343427c84b508a22b7c78d8e1f065e3bdc0028d45001e2174006882f0036004463784d10002320c326801d09fe343427c84b508a211fc6a2800f10ba0cbc006801b15c600242718005028e002c19e86f305a60b6425b86a28017000457184e31d363c6c77b8ae11cb6002c23787c91dce0c0c73884608023360c009833d002a001400983a315c60cf46c18c6f09a20004641864d003a13fc68684f9096a114423f8d45001e21744e484e31d362b7c70f8011002e1d14105820904061a6c6ac86f30166173c06b86fd086e02c42b78299052a132c2ce8857003239743768a890681006663784d10002320c326801d09fe0cbc27c84b508a2003400d80b71a8a11fc70f80051cca024402686e708de12640f4866300aa084467c812f0fde194200bcae3067a138c25b8396802b3b9c18183d905460d042a087791ce23564105820901661a6c21b86f30b3a173c119822b01ae17d4058884708c2106420e8026802731bc26880011906193400e84ff1a1a13e425a845108fe3514007885d065e003400d8ae309c63a6c77b8ae11cb611bc3e4801318de13440008c830c9a007427f8d0d09f212d4228847f1a8a003c42e832f001a006c3e4854d15c6138c74d8e1f080e00f42ce809080273b9c1818e7108c1003e00e8d0d09f212d40078ade8017172c0d5854f0b56201c1f3800b15c215a439f83e5028e1f8c2ca89c90aca2a0411285a701ca088c13a867d1536214442184cd0ede0ce41a58515115626dc22d88da8023387c63784d11906193400e84ff1a1a13e425a84511b061f5c41787c90bea39742ce8407007900361098516801331bc26880011906193400e84ff1a1a13e425a845115be3c6c1978ae30b9a271405880091dce11fc2d586c9002600343a2820303ea35146ac82130a2e02cc6b085030036005c25b8e71002a12dc2d589c511fe1654008833d008e1bbc3c6872512ae249c1cf4015802a360c55080e5070e0d4a00acc6f09a20004641864d003a13fc27c84b508a20cbc10985171ac2140c00d8e5d0f9202dc1818e1f15c63bdc0028437002a16747428e870dce39944ba8373066e07a405e8e7903fe15740ee81f9035214447898775105a142c19e83a303921d6c67c85971069005e23f83031e363bdc5708e5b0b6a11bc3e48d830a9a10dc7388014801b004c57183d90ef200042e68ae300120f64641864d18de343427c8013138a39c41818ee70162134400e84ff096a114456f8f1b065e3bdc5708e5b0b6a11bc0088d83008e1f5c0ad82130a2e05441a8854b001a35146c1859508fe0004641864d18de343427c8ae3007a10dc3f7887d0cfe123c09a86251ab1003600a800d003217cc56e40159c3e1f242ce80f68027138c5714009800217344e280b115c6002400b874516821b2401180010b9a271405880170e8a2b8c78d80091682080c6ac8e1f18de1344641864d003a13fc68684f9096a11440fa8d6108fe351456f80b30a060cbc10985170036005472e87c9000a007c6c184370b3a399436485ab0412082c2e38e71004a015467c87ef011e004c5448340804b39e456f8171017a02dc285882d067a0e8c34d822f004a04dc24c84b705461bbc235804b03c61e6431c80290609008e56e87ef011e004c5448340802701b41c585ab138a0ecc0098149025a05444c68110803f1b242d58045110227142e68aa10fc6201c03281e50b060f9c18a89a50499005647f8a810d1609d421e80150d21005e0048ae3067a2b8c00b8009096e0e5a00bc4e315c5004e036838b003d003e01d83ef00f9002600085cd138a02c4570899f00121d14540868b11fe1aea004cae3000217344e2888115c2138c4cf80b115be008c2ca8a81080e2b740b8806511fe1dfc26686bb001e198c3fb87b90112091a000c009000a2b8c00b80130d9200b425b833d0dde000436186bd03e21b2c429854280032b8c004833d0056005c002800106820f6401687ef054612dc01783c70826026a017cadf04e22b8c10583d90012001415184b703961a9c310805f0a7a103437a402d80122b8c00084b7000a2b7456f8017005600b200bc00900562b8c1ec877880270824105869b00b50006015800915c6001401a800515c600240158adf04e20344319886d0026000456f8ae301a2004c138802b0bd20014004833d019205cc2b781cb05660e8c104869b010a0e6c1e28ae300120cf443689c9005e0014571800900562b7c071833d04e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400080a00000a04000a0000000000000a0084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400080a00000a04000a0000000000000a0084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400080a00000a04000a0000000000000a0084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 101, 103, 157, 159, 174, 181, 183, 205, 207, 215, 230, 235, 242] 0x408400080a00000a04000a0000000000000a0084000000810000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
