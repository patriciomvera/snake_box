import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18ff1862e)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xba1642a845) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d236464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842f851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3382f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722d459835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac2582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15629451883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b45282d) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622bc48831)) (.fork (leaf 0xee17c2c857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220430841) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a23346284d)) (.fork (leaf 0xe21a432849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20230440841)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x63e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d42a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(finish h)⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1762d459893)) (.fork (leaf 0xee15c29847) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x15224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba3346284d)) (.fork (leaf 0xf61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0xea1a432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2b84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0xda1942682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4e01c)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4b81f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b9)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2d45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1101d1)) (.fork (leaf 0xde1ac2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea2d44a835)) (.fork (leaf 0xb215c2a819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c6384f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1662ac51883) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e22c456891)) (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045f8a1)) (.fork (leaf 0x1c61cc35863) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x10f195) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45582d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1a233c668c9)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c437869) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21642a849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744680d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d432863) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c53867)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x1101a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba15429815) (leaf 0x20238440861)) (.fork (leaf 0x15e29c4782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b5)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xea1642a845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0xf61cc3583b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a452889) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3446788f)) (.fork (leaf 0xf61ac3182b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16629c51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432825) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22844c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45688d) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1622b454831)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8bd)) (.fork (leaf 0xe61ac31843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1742a84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c460881)) (.fork (leaf 0x10f1a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda19426845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a23346584d)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6354698c3)) (.fork (leaf 0x10616f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21642b819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1131c5)) (.fork (leaf 0xd219c31847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846e8d1)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac3182b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1a432863) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a472869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45688d) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5702e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x106a0b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bd)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xea15422815) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10f1dd)) (.fork (leaf 0x1021f43a83d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x110a1f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10f1ed)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a23344684d)) (.fork (leaf 0xde1b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x103163) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1541a815)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce19c31847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae15429813) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c841) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c434831) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21642a819) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea39452865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1a233c658c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1141a1) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1da2c45682d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7506a)) (.fork (leaf 0x1161a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b3)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xba1642a815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e27c4781f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842e859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c6584f)) (.fork (leaf 0xf61ac3184b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15629c51883) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19422825) (leaf 0x122814))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825)) (.fork (leaf 0x1da2b45288d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e22c457831)) (.fork (leaf 0xbe1642b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6785f)) (.fork (leaf 0x12622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c470881)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2644a893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635469893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x10f1c5)) (.fork (leaf 0xee1a433863) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0x19224444809) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c631461883)) (.fork (leaf 0xd219431825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1e61ec39863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e27c4780f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b42682d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5602c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0xde19c23827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021f43a86d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be33c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10ea1b)) (.fork (leaf 0x1c62ac51883) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1642b847) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844f821) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x202304588a1)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x115195) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61d439853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2b45588d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b42682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xb212422809) (leaf 0x85)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xce18c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc578ab) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1622bc54831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043e841) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c437851) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b21642a849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744680d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2744681d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1101a1) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b44682d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x73066)) (.fork (leaf 0x1131a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134838))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215422815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822f45689d)) (.fork (leaf 0x10218428821) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce31c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x10e1d1)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2d452835)) (.fork (leaf 0xf21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e639471863)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61ac2582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c629c51883) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1941a825)) (.fork (leaf 0x1da2f45682d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822c456831)) (.fork (leaf 0xee1642b847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c48821) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023045f8b1)) (.fork (leaf 0xe61ac31823) (leaf 0x120810))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba1542681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e27c4888f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x20238460881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e31c61847)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c4768d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21642a849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1151c5)) (.fork (leaf 0xd219c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x19226444809) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3746684d)) (.fork (leaf 0xf61b43582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a631c61883)) (.fork (leaf 0xea19431825) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239464869)) (.fork (leaf 0x110197) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xbe15c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5d03a)) (.fork (leaf 0x10d1a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844e899) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x10a163) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b45582d) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1be2844f897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457891)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x20220438861) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c428831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2c45782f) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1161b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1de344678cb)) (.fork (leaf 0xf61bc3582b) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219422825) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5683d)) (.fork (leaf 0x10c15f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12a617e85fa82cb05943b08b7889472ddc18382cc89330b345bb448d96e227fc36f44878916153a242c37b06ee0aaa241cb7502fe16041a6442186fe1082240c83508ff2cb4587447b82e609f2236c449088a0aba230c20916e911760048ad516762d5a22ccb1f166e2c5222bc95f185e258a229cb2d165e1052227ca4914960ab2218c6e316e110a64fb89ef1711109e3738b7088430df4155440b89362dec24884a916f22cd4205441182360474157440f8bd20294139440d97ba212a205c8c91536298a204c3f707ea0aaa202c27d179a09e21ffc3f307e20aaa1fdc3cf07aa0aba1f7d00120210d661ac8e6087970d6472f43c786b239721e2c3591cb50f0e1ac8e5886270c4c6bb43c1862635d21dfc3131ae50eee1898d7087730c4c6b74321864235a21dbc3211acd0ed61908d6487670c846b143b186423582191c3231a950ebe1918d48873f0c8c6a3439d864635121cdc3231a850e660058d3a865b0cb46754397865a33a21c6c32d19cd0e261968ce4863b0c746654325864a32ea1b9c32519710c9e1938cac86330c9c6554315993a0c5418c8c8e86e30c54645436f96d619720b3cb6902cd017e5b6805e86db278c61b89e686d7280c50c89e686d32dec59f88eb15110d9e50c89e086cb1c8c3928b8886c70ae434e869086c339d44768e7686b339540008e56869b08145ba434b810e01fa1a4c3a500720eb219acb730fa6302c3e8432f87d211141a7843c8653330c0498cc4864734fc15f8d40864335746af818183022dd218dcd4d178a353a18bcd791af6070e0e18b74862735ac1728d6c862334ac6948d01177a340a005ccef00160cac1968d250622336c6758cfb00160cb418e8d250622349c6878d111a02340c67b8ce9065e3362188cd1719a22ecc669400b866a0d241968ced0656337c1948ccf064a33041918313062e0c6c19083110016403c8068c508017002c62f4311862231b2190c32118ed0c6e18d8c84862f0c5c64a431386263292191c32319650d266778cfe866b0cb4195831d1a2634546808d0319de33ec6758cdd065f332c6618bab19890c5618a8c79056e31ea18ac31518f90cb667082df19c50cae18e832919990c76195832d063a0c6418a8c9f194232646468c8f191231f40da8c7a865b0c9c657432b864a32f2194c329064e0c8c6584329864a32fa193cca7000632a2192ccb5057232da191c313063a328a189c3170626324a18bc31b062e320a18dc321063631d2190c321064640348058c4e8647002c62e4321862231aa18ec31306323242189c3170626320218bc31b062e31ca18dc31b063a402c8048c4c863b002c62d431b862231a218cc313062a31fa189c317062631c218bc317063240248038c4a8633002c62c43178622319a18ac31318de0c5418b90052006311a18bc00b18a90c561888c6286270c4c18a9007200a312218ac00b18ad0c4e632831196da3182005cb6918a500260048c0900150c0e0048c0700150bf60048c0500150bd60048c0300150bc60048bf90015001e0048be1001500160028b99000d0b960028b97000d0b7e0028b95000d000e0028b93000d00060008b9100050afe0008b8f00050ae60008b8d00050ade0008b8b00050ad65b78b6b17090abe5b68b6917050ab65b58b6f17010aae5b48b6d16fd0aa60058b6100110a9e5a9800a851b2d3c0054275968a002a138caeb001509be573800a84db2b94005426b91f6001a134c8b10005099e3c5800684a71e24003424b8f0e001a124c785000d08ee3c0800684731dfc00342378e86000a11ac741000508ce39f800284631b0c003422f8d7e001a116c6bd000d080e35d800683fb1ae400341f98d16000a0f9c685000d0766341800683ab19fc00341d38cfa001a0e8c675000d073e3208002839b18fc00141b58c76000a0d6c0070c7200120cfc0070c6e00120cec0070c6a00120cdc0070c6600120ccc0070c6200120cbc0070c5e00120cac0030c5a00020c9c0030c5600020c8c0030c5200020c7c0030c4e00020c6c0030c4a00020c5c0030c4600020c4c6150011061e2fc8008830b167400441838b3600220b8c597001105be243800882a31214004414d86e600120a4c3710009051e1b78004828b0db4002414386d600120a0c369000904fe1b38004827b0d94002413b86c60012098c361000904b6197800082570cb4000411786560002089c32900010436193800082070c940004101863a002207ec31b001103ee18c800881f30c5400440e3833e001206bc19d0009034e0cd800481a3066400240bd832e001205dc195000902e60c98004816f064400240b5831e0012059c18d000902c60a48000815f051400040ad82860002055c141000101f605e800480f702e40024079816e001203bc0b5000901d6059800480e702c40024071815e0012037c0ad000901b6055800480d701f4000406980f60002033c0790001019603b800480c701d4002403f80e6001201cc071000900ce0378004806301a4002402f80ce0012016c033000100ae0178000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x154e2a98b7c8e6729945bc473194ce2de2397c7cd16e51cb65348b788e4b0c0c5a8472394be2de2388c2c916ed0b2e1658b768e1f0ae4348470390d22dda30cc86316ed0e7e42f8b76871b002430c4327873e0e346998d351a5634a41888327071a34cc694871b1a550c9e5b881231a2e346c6838cef064d0e361c687030e1e0e3467783271a1233c41c4866506520dcc18c867906e2321c5cf8c888e1f0e346818d0719de0c9a381cd011a0e33bc19346ff86020b3a2adcf150ab63c5a37acb7710f615f20f1c1e316e51bc64fc836c8dcf2dec2f68b7b02fe0c5a372cb75037a05e41a646e393c230d44f346a796fa1a9c2a746d996ea05cc109820e8dab125415546d38012180c30c46cf80c60aba33cc67919350bf617e8fd48d970bf47e9438d871a3482194c329198d19963328cd48d8b011403283a68c530a1414182af068218a41d646c3814e0c3413946c184be2f1c13143d79d8e0f5c76446bf9e2a273478b46bd93fe15bc4f1890d055905061d28141074d1aee71d83051c711ae67048de71bdd1ade76389711d911ad65b880ed176e03aa355c9fb13ea0de41d246a990e62182353c91313c1160e56d858316f51a6e0bf85028d1f0eb45ce83a88d1b02b4055834c8d170d1420a46898bda027c139468596fa127c341c5810a9108361068b748d032c9458f8b888cff2de45978345099115262a88bef0a9119f621489e68cf72de41a285d3099103d65b880f5173a03c232fcb79068a170426446438bda09ca319c28104f50e665bb81b305aa0b2a191c58903521552190cb4b0cbd0c16450830516ed0c760b1859486372de4248855d09910c5e2c6863282cb0adc321416382c605945b94313888e110c5c3400b863619ec1898321064a356c191800b19de0c5c67b83990622342a005c39906220c746878d23001634f233dc1b91b090c6e6cc8d970cf6361c18d8d888cf70c946ab83b707820ebe0dc8d82864b0ebc33d838d1a460c9418e8d108cf734e41c68d1f1a2e34dc6958bbf1a510e361928d0d19de0c9e18a8cf2864b0c5418b8cf8862b0e3433d867d064a0c9c33c83148cfb0ca4664467b8cca335a33ccc970ce6326233bce47000e392233ace83000a3a12338ce9112263a4a2bacf43145e3d121cbc575072e2de47d38ac71f5115d65b98fa70aea3ea21cbcfa70ac23ea217ec2fd1fa22cac7e742fd85fa2de2196cff106063fca195cff900123fea18ec31719fa0cb4332832b19b50c5e1cb831706520c7218bc66519b106e66bc81b91af20c5c5bb879d1af506e65b98d7b03722df21b0ce7706c22dec1af8e748cdf0a14047825e8cd70ab448789e08cd305d4109820c8ccb33440548cd28cc334a469587370e620ad232ecec11daa3b5c7638ec91d762fcc759464f811201fa104c3e906721072102cb75040a02d4104464d856a192616f82ae87070d5c1c183308c8f1a7c4254645830202a4139464196f229946168a668c7f0f9c1ee82ae852315d41a4428b84f609cc04f82af05220a2c5c3463d808a0f9c1d341778bda05dc31dc5bd0c73027c157417782ee177231bcb2b16f118d621a813d087518ce1ae84fa8c632dcc0d9856703c918be3e78b728387070c3ce8b768c5b1c24101862b8e2a0ad2314c28105060a1c15783d90c1a2e1a312c3ad06922de426784c902921892313cb2714762c5a312c0d1055d188e43f82eb16e5188609d82ae8c3f155c2b18b868c3b1b945b8461b975a098230bcb7302b6084c0f446158506056c131461388220abc02180f68c23172c143825e8c1b155c1ed83ac8c170a0c0a782628c13143428782ae8bf7031c06482aa8bf3129c25282aa84071c2410187068bef0fec1d345f58b8212442dc45ef94c22de22eec28304f516f61398279016e16ae14282ae8b3f0b5c17788608b3b1ccc39a8b888b372a7454c8a9715360ad4396872f171116667c58a9f1f19165e4eb89d90569165612e8ba704c115862b08b7c870f0e1c2a745939426287c5c4458f8bd216e214ccdfb053237f22c5c827105a2e222c2c0b5055d15f65bb8799107221822bbcfd70be63f622b7c90b13c515ae43d88608ab727544e882b48a8f174c20a420b9792082a2a2c2bd10c915066da8dc88a4f37ec1448dfc8a471c5c38c84e28a3728844f6451996fa126c28bc5810a0113b64ff84ec858f0b1c5bb451596ea083c5e584608a272a346178a90849309245b9450b8f3214263aa874c8a0b2df42a48bfd0a9914062a48b7c83fb07f4117870a89ff3eec17a8fbc89e727fc27944f99e2a112c78b44f79f163e345548aab056912de43d8b7705fe12da27aceeb1dfd13ae7a782f11ea1092e7ed84ea8473092c11c84e089e7241c25f44f190ca2dda276c90713c908ee11d8fe489d708ec7f144e595322a5c5c444e396762cdc5c444e1951e2dea133cb3b113e2d5a125c24b16e5094e5bd8a8b188a2a3a124c25304921f2a11cc23916e5092e133824b0f95137e20c8be7083513765ba858908c1136e7c585111f190bf67e785d51fa108ee7ef82fd1fc108e611c823b0f95135e4ff84be89ab27fc48384be899b20ec41c82ac89871b7c5b844c196e221ec36f44ab920e12aa107c20f16e912fe51089e4897b23b45bd44b796ee2244166428f9bf60a3c6fe44af92ba30cc4ad44ad96e221ec24642c5858a2dda255ca1913d5) (ReplayFast.packedGroup 6 0x1fee01e87ec8ff30c1417f839e8fef2254436874a8feb084c10b846c85e70b6c179874a8fe705e43a147f196e615c40b081e183c22f3c0f147ef8426085c15747ed868a15c41d247eb8b8216e23f4c931126e17ba3f3c2ff05b6069416745dd814a02142ee45d5965617545bc47e596e6011410b87368fc72dcc173815303c51f8601d81c50e791f7e5218a4505591f764fd89f513f22dc42b38047074d1f6e2ae83790a9d1f665bd85ed02fa13ea3ebcf6b1f011e767b58f7c878b3d7c79d83c48f1f3c6479443c387863c2a3c6cef31e151e2e7798f048f133b34771436186c23ada3c3cea31d6d19de7518ebc8ce319dc33847859c02385235dce011c35142e2858dea8d53375c6f546919bae37c21dcc3b91b9106e60dc8da68cf336346d3467583723682332cd8d1b410f0e1e1878f1de90f0e1d9878d1dc90ece1b986bb1d9d0dce1b086751d710d861b0837307660f0c735436186c23a921b9c64d06e61e2c716464d8c9a1e2470b464d8c0e1e1c70146078a161e146f6450b8a1619e46ec450b877219946e543b987620ee46db43b183720ec46d1434b8572004c1ff834a83730e5c0dc8d8e80b307045bb81a9038e1aa45b94035801e003415b8059090a00d203fc2b9018e021c03f44ff87ce25dc4c083dd0c9911f634c82b9106e1acc34843ef857e291441c850a87372d2c4c340d588fa03520b4c60702d10c5618a879c86530c5468d832909fe34c21cbc31507360fbc68e42fd872e0bf23c8c79105f91e561cb87948fab1e443ca47d39f123e623e8cf871f311f3e7c48f968f9b3e1c7cb47cb9eca3dda3e3cf651ee91f1679983ca8f873c4c79247c19e223c923dfcf131e451ef67888f228f773bac78047b99d863b623dbcec51db11ed67628eda8f670efc75743599c420d623d8ce2306b11ea66fb8e0a8f4737e470647a19ba2378a005c00b1b851e7e0058dc08f3b346c1cd43158f3a0c5467a479d99e23422195cfe906550f067f3832a876f3fa47f643af9fce3fb2192c3251b550dc61928da880170c940058dac864f0dc46c843258f3a0ebc1e083b7064e0c946ac479d86e236523cbc3711b250cae7f5832a84773f7411d42fd9f9a0bf23cacfcb05f91b2e7e486ca8f273f1c36543979f4a0e5a3c8cfa3072d19667d086588aeb3e7c32c44a19f3a12821e5cf4107950f1e79f83c689d73cf427585751e9113ae2758f548f1f3b843c6cecb0d773ad433ac3611d410efe73883be877739bc1dd43b59cda0ed2338ce6907650d861e186710cea399c1b08e788ceb19d474346718ce23a521acce3506b10e76718839c871338bc1c446779c560dca1e1c78b078619dc71486bb1c7919de33b8e4a8f17384c3c4cdff0f0f37a43c2cdd50cf3371c332cdb30773367c1d8c1b91b150e6e6978328837313fc0dc83b907623544696839a837306e46be44ff9a320fbe6788d048633322418c432d990e0c62195c3ef06560cb47fb432b86563ffa1f7c3ef09fe0cb47fa44ff86563ff21cbc4ff1f720e5c7d744ff89fe3f0a32cc6591f6e0e5c7d6465989fe3f02250c4a11f6a0e5c7d544a189fe3efa1e5c3cb0aea3d321e5c4eb1eb10f1e1e385751e950f1e2758f56878b0f142ba8f46878b13ac7a943bf877e0f141b08e80878b19d474743bf8ce23a721ddc3bb077e0d8473f43bf8cea3a321ddc6711d350ed61da83bb06c239f21ddc6751d150ed63388e9887670ecc1da83611cf50ed633a8e88876719c474b435986b20ecc35d8e44876719dc729439d87960e7435d8e42873b19dc7284389878e0e2435d8e40871319dc7274373878a0dcc35d8e3e86e719dc726437186e20efc1938d5507690dc60dc8d8086530ca41dd83b3073a354a194c1b91afd0c661c4866506520dcc18c83710cf1012632c804916e1125e2508b7b092e29045bc47839f62160c7d946219e6e11a479c433180020eb41a4862106611516182854481430ae4050807e82970afc0de817902951e0616a816104c11dfe000890f11ca22f234bc2b90d2e1a423bec2b9010a01fa1c1c00107051dee15c80c1014201fa3bcc85f16ed19fe594867e8c370a0c0ad861b0c29142615f85088eeb0ae4052807e8bbb0ae403f459d82e617722cdca97153216742cd4773857e06ec0bd814a84cf0ae434840098012099a1c0c38106cd1dc65bb82d7059915262a48b7c8c9f032c15c80a307da193a287c83106c50b2621f8bb10871079e5b886e1182e109a0d0cb77058e2f4c164417585ca143c0ba821302ba06820f2cb7303ca2f040f3476f90c62dda05fc2df017d13ee27d8b7a8edb001c456476b8faa2dca3b3c00111791d965318b788ec72a2c5bd476195262dea3acca8d16f51d465448b7a8c1f2a445bd43038606183a078c0f116e11b7e36f8b708e9b1b845b8474b90ca2dda3a4c86116ed117650f845c8e8f06045b787748e8b0004198468780061a1a264c4c916f11d0e15f814a89130bc4244474185ca1e3a39fc2b900fd03ae0758b7081db03b45b840ef81de2dc2079c0f316e11cf615b803486eb00141ba44cf899e2de2263c4c716f1132e2658b788e7713f45bd45038a062dea2d0c2f50b41081e1038b7483d707ac5b9473983ca2dca0f0c1e116e51cde0f38b7283d307a45b945518aa22df22a5c54b16f9153e2a78b7c8a9b15345be4735857e1d3218fc007063d))) (q (q (ReplayFast.packedGroup 6 0x822315c7130c55114e594845313530d145bc49a7868a15741d249a583c602ec39c49a3920e27fc4f249a184b602f412f4121867e0eb208fc11f02422e1a4cfc3e906b62002397cb730aba2de43af8ac70e5d267656383790a99266e5bc855d0cf526665b98161007a06c40f1412386220e5c0918d16932f0c1413d499587462fbc1d549919322104a4c9c09112ce174c4c8cbf5082924261f588c58b8a10523e2ca2113c11e0e17282b4864f1e0c6ce8b7516e6362446c83271b4a36e2196c32d11891e4619687908c4318843e243c5921218841e244a1865a1282275c62109d51e5e3c187968ce3233c33843b5919e0ed21ddc8cf07751ece46787b286e31e0c1b843198f060c9a0dcc3190f0606e2192c78306490dce3c188cf06320dca1b0c3190f06233c1b0450b8f060c6428546078f060c6430343b386321e0c46783b31dc519d618c87830ce919363c183190c990ee63c1831907710ec63c1831907610e5e3c18319072d0c463c1831906211e8600587a087871e0c467831907851f5619687d485fb0cb417e4795865a1e5232cc32d0cb115d619685748f9724243e547c792121f1a1e3c621078d0f2e3108f350795263e4848f60931b24247b1498b94121c924c4c17d0e85261e5bb83010ee106fe0f1803303d106ee0dd81bf0555260e5bd817f04f525fe0e481cb055525ee2a78bd70aa5213e2938e06909b213c42682b492f32dec15a881f11be138225ec92909122e1a1afcadb0a0103ce1af84bc81e303cc5cd80f082f716040bd834c8ed7050c157462f96e61dac60d862e92e7081c5ea820e8fe32dcc02382e70fe113fe76384ff1d9125c65be8589038a14024b7c03b01d925ae6fd82a51bf925a61ea80430755259e04885d3082506865bb82d70341258e695871b1a510ca677784f90651258640f8a3b0a25257e05485f304f1255651d881f0e61252e5bb81c1128b0bfc165494391920ad249fcb730c962224397493996ee0c040628710926f0c643c183b91b3924d62b381b31267152c5ff854c925f2ddc16d81b3093124a61e883d3170d249650c89ec924724344fa89e292432df42b381a90a9d247e045828504c524765ba82ff123705fc10649199066245e17f8498904f36bc46c882716e524561968f8511ea1f4c3ca8575120b08ec3c9824b1209240e54f851f16f51e7e43d809116e1002e3c1879f122a366c4858903001524561b8800a921723646c3490996fa3d6c24b8f5c8f0735340b18d4e865b1e0c5be431992120c64024832c92132dcc196804b063124167f7832a92070c9c192405180a200dc39e4317862e2dea45dcab9156e0ad23ffc2130ffd048e69581231a5119565b887150caa22ec480cc150e991c6638b8719171122ee45d8b708c5b0ad4333862c91ff00dc027873c91fb16042aa48fb96ee070418382c48ac315845bc45d996ea016c5ba858d02fe06fc1a64099807a1cf2040c099010116ee2ec85bb0b711c7e38f871d171123e627d850306aa035c15748f7810e1dea466cb7705fe233247acf931f2a136c7bc8f7e91e70f9c1d148f19b5e08a46d848ef9b3a19922b6c56d0b9a0c0a476c219170d0ca677b83159e123c6a188c31506220ca2473c08d0fdd238e7538eba91bb36bc4128db091b73e2c55c8f8c91b336bc10d8db088ab3c5422a8f1691af3db47bf474f875e0f022cbcf150b2e3c5a2f8cb3f0be22dea09ac74f0e6904be6958d29025e04d415748d58e6a0ab2469cefb11a33c3478f408181021cfa467ce63068e3992466c1c10589232e7c18f92918f116c15748c58faa15d411d8793075e092c1e048c19bb637ba405c80b16f922fe5be8581116922f634c870e9177195438a861c91731c4c358870a916722cc5be48b78d661c3a45acb7d03821402459c1c10c6f162428045d78bae18da458c6c3115e06043a848af8bda05fc36148ad83b207543a648ab92fe25ec5c448a996e21c4c34f8430908f2de440f8846914f2de42b38b730ebe2b1c39848a58b061532451c9f314021392450c5830b12256a44ec8c50efd226e2b380470749226613b8bc904f1225e404820c9127084c27f45d58b821752446cb730e722f0c0f5488b8686111420e488796e605043f787388ca320ec42f86510999221609c8137170d220e1cf8c230e9521b631182d50e9521a614181731021219e0d782aa90cb02a4053870690c72de45c484e5157a1cca289c51316f5218617f82ce90bf1e6c3cc82ac8ca319440b241a382a6068c3a14859874e2f941d54291850a027c13b423186920a445638b72845b08b4118870a8a131e64284485796e21a84389843090a32dc44fc86a10e2621ec218484796f21cb439888c70eba0ad2135c73104d617ba422ca3d147e0ab2420c8c10ecd20fe0e081a916e621cc0e18702907b28f4406482385da2e1a111c5e90be62c3210ec21d044611b2410c14b0555207e54d8a9d05691a5e3568696903b07040d48b73038615aa40dc4970916126c5bc8b29161d20662d485d4902f0c1417f874a902b2dcc10b804503c9204e5d6841a902309ec5da827c84172dd41058460901f17142eac5d5161d2036461877e9017152c5ea85528dab124c36a480985f60c3c5c3480796f205842b883450cf62fec2634805912a21bc3b7480381521acc21c480186721d123ffc15d03d11ff62e280890829) (ReplayFast.packedGroup 6 0x2a2e036807104bd2a265b8808b01e9263e78d84eb931e3cac2754a8795623e32542cdaf0b1636c2115cdaf045636c2541c07900fa097a03ac07500f6097a540c02100320c042de4a7f96e210c4605861c94fb16045bd4a7b88d227e41a2841294f326c44da85ee94ef008400f812f12c62dc2536c3470e6529a6598872494cf136c27b8b7a87cb3b1c1f28ec887c33b241f08ec68f1f3b1c5f98ec8878b1e3c1e2490d96ea0704486470794421c1a532ca2113f227b20f5cb7303d62e840f44123824633bc1888d1712c60314680839682472dc46818cef024503c60788b7094c7051c1574a6184b601dc1304a5f9bde381252ecb711a06048a334c66916e901060208299842e07b2147c299051e2e1a2d5c2830b55296e5b8804705ce03aa281c5c50b7113ee27d813f0a0529665bc8b2912a9192e0e5800d06fe00ec3254a5380760e92528c3eb0bd217d2527c2cb17720b12307c81f0c1d293650e86e294632cfc3134a1786020a1c2ef80a704f1192e15585fb0e7905963258164941f2dc44ff86570e99282e4fc89e2941311a44ff8994909b054c0f6480d9bf621346fe440388062782345c3a917c60e9a32fc5370a5e1182319c55d0bed16ce2ae8a0a807300e403180ea8a2311a44fc868a82af028c39f40ad8182030c15540ab8b6602ac05640f98a2214a45bd82af155218ca056cb790aba197c0ac8b78815716d42d685b30b4e181407c8157015628c44068a17057e2ddc510866b107602b2362c1410d8920366208b77142e0db45078a09099a20345194a0f9882283c58c8b3b08d22a6454b8a4f085229340a98b72949f024420c4a4d96ee225444146c58d8a0aba523ca1509c9291623489e694833c7c7c98f2f1f060f1c51cc98d1ee128c62d9814b16e9289e05388c2921b16241a6487790ee2afc392456f8ade278c48684cc94270cfc1574a0f964e289a055c15701f20afc3028b770b4e16cc2d685b5015620ec50b8a210cd5282644e8a17099926f65f18418815702ac5bc81591379272e2c487da8157284c0558743141126f60a58b7481572ddc5b880ab141e1d2c18289bd164e0db42348419048609ea4decb71146226f451c8b7716e2283c3a583050156284c00189cb16f60c14055881f04f6054c1218b7310a2105c5f184189473053c15749cb96ea16044e5817a94572dec2c084fa937b2ddc507874b16ea02ac28e8a37137a04c451549bd937a2c6421f82a7145e279c44a88a2946f2dec2c085028a3b147454f8b7a94632ddc5b88b091462284c0558a0f02b21d2c5bc8b75060a28ec5bd858102f6140c106851d01a228d601882ae946328c45bc8345063528c65098a3b13122dea346c3431465055e0ab8b090c0a16cc2d68a31015a28ec0ac8b78815b2dd405580ad16ee2dec2c0850309f6034409f82af146a220c18289cb0d1928d60a98b72946328c40de8b749463055c2d385b313122dec51d8b79068a0c6a50dc0a90e1d271607982c882af03e42d385b502ae2dc44e28347145527160ab80f90c0a169c2d985ad0b6a27145188b7716e2283c0558a3515f2220c3a4830502b22de459381630e661eac50d8419048609ea51ac15913bd28c60a98b7294570db437884690839230e21d8be90871055e51588c314620d1c0ab8b7302b2277a518c5b302962dd20abc15502ae1d92511c90f0f89230e2d98a31146a02ac51582bf142e03e43028b770b4e16b42da8a2302b22de44ef88c3099a0ab4441830504e602a438789af06d928d60a98b72946710745d48416946328243a181bd16e928ae07c85a70b6616d45138b75164e2de40ac814a944f119c04884188ad72ddc42f856a9447119c20e4a05831e062c5028b76943711a45f186df0126105a4efc9df16f1285e48887c4942706f45ba4a1196f22c9c51d89de941f21ec0a98b72941b217c2cf480996e6159c4044a0b90b2010c3144a098c462dd2502c87310be1d22501c833165a2c624efc76518361cb24eec00308a20aba404c04703c517de1bc85f68c67000c15a40f981f2110c22385fd0c0216cc2d689c516ea02ac2bd8313101218ca474cb79068a18923b3c8e90ecd276e5948b1893ab0d9c50c8403922219aa07cc0f90b66100c48987c493a7054c173825a93a327fc4f149cf88ce226a4dfc347118610524cbc467134d196e0e1854e8807153c0de8b7481fb0bbc12d40f9880618145bb85fd0c02169c2d985ad0a6e14bc32d8b73137e265c07c80fd1105265e22184470c3d03f64e780fd132d273e182820c81f320cc319828101f2097a43fc87f10f603ac0218b70938b052c5ba49bf8c462dd232dc55902a60c4c170828104c9188e055814a8807100c29b85570c4605e45ba46238bfa18042d985ad0e86090c13d8b7505f60c4a246c30d0699100e2d989bf0c0a2ddc201848d0f3e2dcc0d78622891b2ddc15f89c5012602445b8848d0cae196c3a48b7516e606ac4e749bf937e11b2256cb710cae12b24e4ca3b167e2c62311cb730c4627224e7c21703c927363a58305041d272e018820c9393054c0df49c59076024435e8b70880716cc20189130f89270e0b1873690f321cc43c8738938313c418284608807100c20383ad0692051c15789bf829e052c5ba49bd967e2c624ddceb31da23b4c35b8e9f0f0d03b6076807501dd204e23b80a7086908261f483391026)) (q (ReplayFast.packedGroup 6 0xdce6e28edf19de0dcc3c48bef076524162bb87951209304e06982609177240c16f88ba981f175c0488990981b02445a64c0987d62c325f9cc0917e62df2605c5ed1455302616082c316fa15242c08b74980f371467786750a82242c1dc46bb8d760e22602ca2116812b665948ad898070abc1fd833307552d3e0ac8b4e97f72c4c6218b0c97f311d41c64bf782fe20425f9c49f093a17ea5f8c161169d2fbe3c78eb297db37d435c421f843a087c18945d58b82175c2ea8c4516250a962188c0d084d0a8615282a1055d213e5be85671015133e6f38df3109d132e2678bc709952fae2d586c097d33c6c21b4be7808a0f543454be1808a17da5efca391f052f76487891105592ece0cf819b103e2aa45bc855d1765294e2338a5297b711b420b4bd596f22a6c3964bd388e22c025e8cb79068a0c6a433c1b710cd098e30d826297971e1c5e2c7850ce12f0e3378633855e010c3194bbf806e1a2a025c04900962dca03fc0a507da01fa16ec2dd0ad92ef6494831308e2117c2444bbb868a0eb23c5c6d512fe152a1e2c78b0789098e2d582af011e098a5dccb791536277a5dbc43d176a10fa5d9c5c1068a12442674bb188da0fac20f42939bf60a4c6fe4baf9ba6149c6ed8a5e9327119c4c94bad9a5634a4395872917112eae2b4854c975317a43614ba782b2052a1d8ccef1a2e258c1d84a5d8b5609f21cbccef072e29723b1cddd1bde1d8a582c0a716092e861e38ebe905f20bc41882ac853b0fec14e8928872f258c1cb4b9f82c620220d9c1b3173b159c2a6411f823e22143844b99838221824ebc4cd16c504a609483df0911264e1a289928f0711444eb87828c7f3b1c31f8ec8972f029c21a4b959daa19747638ec916863a9c4bb880d17270e247028e1897233b1c5728ec8971f11a41b64b8d87d20aaa5c5c0d3055d2e16182870697070604129443789d63db221ac43517ea10da166cb7705aa0b325c0c07b055d2da65b48b0c96ff0ca42754b6f9eda1b2c7bf8f8f09412db60aa84c896d7105403c841c87132bdc1c4467195ee19c21cecaf707391ec657b87b086b32bdc1ac437395ee0dca1b0caf706c10ece57b83b296d330a458b4b67855e11b419f841a8f071e0c1574b658aba2df21a7c34f0e8902d605a80b303d12d8e5bb82ff0589239e20e8419067e239a5b0cb770c0a2d1a5afcb7d09162d762af854e96b701a4139450782fe141a5acc2d510c12d5e2c4850496ab058416a808904b52d4e1fb80a30ef92d4635f8f02969f174c12d4b4d8bae2ca412d49038a3a240c1574497892e2df25a5c5690aba19025a4cb7d0ace06cc2a54b4796ee252c5dc88cc968b36bc4158db096873b1c4c08ec88ec7149c70247238ad2157439145bf8b7e0c0a3a8cb7b0ea231043b14b4193ea241c4f540f99f163e3455580f896632c9c4e44b2f90de21f45c44b2b88d227d444d4b11831a062c4ea4b0b800a0ad205bc30104f202dc13940d196f20c6c2ae80d096130a0c13040d181a2133a583c4cd13912c1618082729503026c5404a2b96f605fc5154b01850e0a045c34aff906a20dc1564a8996e2046c5444afb96ea0bfc0e0848290af2044141863a8d432dc43508c0b10ad2bde71382eb1c490c961928d9d1b4903e67c580f91f1923563ef88d495eb1c8c545cc410bdd1c9e2eb8b2708311c863908727056903ee12d80fb04b916962eb85a51629262624f8988869702b41a54219843208545c34a83855e16ac047807580ea2a0c54580be862f2dec18b858d06ba2fec39d402f805e00fc1034aef9e363c7435f8f030f152bb65bb82d70bf60b1a350cb710d421c4c30e494396f22c9c40f895514221d6c4a1422788da27b210fc21f044e11b2575ca1d13c127b620d8bad083926362e88302922f2ddc1638bbb05951e8e3d18de71be5233e5bc8b290bdd225e4fa89ec845f1d3411786de91270b5c16747cb96ee070448b477382b21dca3aec75f16e6058c3ae88930e6d1f1e5ba844708861fd444b46218c421f2a1e5c3cb0f950ed61e587c687130e241da437186e236f2192c3251b7d1f2e4c687ca877f26347b943bb8776233c1df8eb091230eec75643c787763aaa177cf31078d0bae1758b7305de22445b848f991f22dea55cc199157125864b08b7a92ab25545bc49cb8d3a22da4c1c9cb16f91cbe2b3872e8be32cfc2f889828fff1ffc5b94935926a2df20bdc1bd02f51c5e44a87170e11227651e889c914f157445347f78fee2dda574c8310d3a1c3a402c80516ed2b9e5938a3b161d1f6e3ed8b7c8fc30dfc3f0469b96f6179c34d434b801a0d2a4cfc37d093a267a572c9770c7e26043c140f98a5603e219ec49307d20cf41c14a4f949e2dda4b9c97316e925ee4bd8b7c8adb11942b643098b0e0c24369488391062dda27ecb7b0276052427e4753905e1d4c3cc873495c720c435686950e1d209e4138db08cf31e5c33c4ae193f2279a56fcb3f162d2b765968b128307060c5c34adb893a127c1554ad990662c3a56bc5f90e892b4e59f8b1495a32df42108acd8aba152a565cf2f078d2ae655c8b789593016c39e45738ae60c0a562c2d905a22e1a32bc65700920e9255cc81f0eba1d92558c7570e6923865bd8a9b11c21d62552c30108092a8606580cd05552a5631087c69527117c5c34a918b322dea547c3e107ca2e1a546c9f913cd) (ReplayFast.packedGroup 6 0x285433e4bc38b3a2f0a428cb7110f621440f3881e99c306f41554cdf95821c9266ec15f0b29336e41988730e9133665898c45161d335e43a874899ab38141ce4cd382b60aba469cebf11a533462fd88928b07160c5be4ccf9daa1eea35bc6b71d3d33360fb8a4e99972dcc2af8cc596e60b546624cc996e60b9c4044cc781e61382662c16103d10cae5be8421169108ee2af81610ba613420d1c23b0655054e5b981530345330e78d82ee82a7054c0f881e895772aec54b872c9983054c0a54cbf91223afa469ced511a532f62fc85b882af129c2fc840902ad309e2218b00835f06bc6134cbb8b8a0fac2c74cb9944227a239ecb11160d0f065bd8b3f0e790ebe1d783c08dff2a8437f4c8f873a13d41e387bd1d7e2a5476a88d310451c8669587211a513236188866498eb3b545a94c1b991e3bda4a2cb77034a251260cc5c50122097a442cd2b110a34a25a1cc81183a2d0c3c3880d1789305e02682aa9817374c6ed86911919239e5b982e704ae20223d8cf0f1e3d0f7e58083df18e90a7614e829b125107ee2fd8af716e1069e5b981a703f51dce23388e68697004c00a834a891f123c3b9464b8022003c32543bb8f620eea1acc35907751ece3d887b2876f0d643d9423b84760eda1d7c23b075d1eee60b87ba96df305c77e4b53982e3bea1b8c37118350c961928c1a873b387c1ce4ab99b7630623c5c78b16f9079e0f38b70842b08545b9481998162dea0d9c1b316f91e160ce8ab88c47125c40c42a5854a2dc2060c0c116a506c6058862282f705ec5ba405f8ce6017a0b3c16302cd00d60d880348ce31e143384aa79a5634a45b7812e94d32a9c7c640a181120282479c04511e5281e5038a6896b306945ac4cb7811e02fa438c88110e213923f0c7e11f152a8e5518f8c98a32a5478f8c50996b090413d407184e601c413d4cb39c0a1aea658cde70ec531d663a85aa995f16ac5e04b31899a2cc2656c61b0b8a2a0a655c5e9188d32a6204844090473de45bd8b791ece16644114ca78a821a422bbcf6d0aed1e1628585270f09329622684888e9f3dfc7c98f8f0aea12843a748d3982e234c5654315862a0bba5cdcd0306e51cde0f48b9b0e6d328e054870a864f0c9c60c4c1d9da63072647cea7191d324e5ba8d9d11b20dca63ecd2b1a5231f40974035819a00d2324cc930ce113de7c58f8d09ee14ac294864896df0014390424b89d62dbc1254ca192ea18aa64fcb7b1536237c3b04c9d83ee09ca147c3e10ce20a3c3c24c9b835a066c0cf897899330efc7c14c9780961b7a64ac2d3059d324e5e58784983f3b1c7648b43183d074e0e986de992336245b98b751b3a236463949bb983a1e3c4dd4c8f9d76320209ccd2b027234a2646c5271c090b3617f82cc991738741ce49039f16240c7c64a6380ca298a644cdb91831321e1e78120990b027c13f4c8384e6096c05480930e1d32067688c1c98ff2cb441b8b0e98fb0b943904c7b86ca207a63cc66712b931de01c82ae98eb0f645804c738cca1502638c9f513c51df6052877c930f2ddc062898698df0f3c1ba4c6d82f21b0a3f0c7e11f1931ae0c0840e865b3b543de8c17152a3bec3e68f0d06592f0612e8bc104bd31a62a08ddc98cf02a444c4635913218d42d54bcb8a821aa221fc46d087d1e0e78a8f1708aa1e0a365c6cb04951e265e5878893b33aa475d478393b21e0a632c4eb1d4e3c6c75d8f0918c73b4460e8ef698c3138c58c4c5f807a07920f5cb7305aa06940f5432d94820cb24cccb7305aa266262ec0050cc1316e01e81e28c733c244c7443f887e10ec1a88638871338641c44c59855e0fec1ba4c578a8237746f74c55814e02da629cd0116e2345c4b1850a98a32b2c3e68a391f063e4c2ba8904989f2bfc23f48cb8b920a1c3c048bb8e361222326c64d0ce1208e3e68a3911960cb23f0c5290a560aba2dfcf8b11763e32171c2e31045030e02b80c30fc10e0e1c182aa88df0bb423785be989b031416b86fe863f0b8c18f436186c20f5c3c44c4b8f0e1e2206fc5c91251037606f80dd074931266fd82971bf9311e434863a8137026c1574c419d8e22ac76441e78ca61c540f34c3f81ca0e9261ec4f51871132e2658b789877237c4bb895c85ef0bdc16882ca98731ef454a4c35944227a20e9c1d3086130ce4fc86de83f700f404c81fb0e6d30c632c8904985f29c4320474f85fa1b2c3a744519e2a114478b49dd850209f22cbcf151e2e11544ee859697ab2de44648bd4985b17cc2f4862698572c044084c2782a62622150cdfb054237f2612c2df056930561528c150861013601b804c98430d843c44aa795462a9c5c44c1f92ee0ad23a7c23b04961d3a1c1c40907051e4e0c0851283071e4c1254151874a0ea40a8818295ef2874570491585d60b543a445778aee245249bcdc519de24da196c57706591e2676f87888f773b7c3dd44f59dbe13d20dcccef03710d866778dc506c1142e6778dc50a15181e6778dc50c0d19d667786748c9b33bc6e2864c877333bc6e283b8862333bc18845419b8a15023d0cdc50f41002e6e2800b1ba237921e1cedf1b8a33bc57b83c2847715dc11d424b8aee092a60ecedf1dcd306e6e28dce983337146e64c179dbe3ba210ac2e1042a07a239ec8eb0ec10136026873c806b00f401a4c1588d20e92316c1550e850ece51488b90c59)))) (q (q (ReplayFast.packedGroup 6 0x23c6044873e919336bc6d88b7511e2339243ec2ab02fa09ea432c5af04f11fe60b986c28e6b2cfc58646e7887628bc4ad46ab842e01541054643849a245a303caf115e6144a29bcb7705ae24e2226c15b182607b21e9c3970f2e369464486650a82302c6e986070a4e1aea1e8c97f1899037e1bc844d01be0f4424b82fa87a3113406f86e70c65047e42f8cda82072c9c29b40df87a2047c5fe80df0f321e6c081836d0de2288433586ab16e20ae401d86d487a3037c08f81c31305037e06f86f116e10b8e266822281bf047c0818c050aba0f4c34783d507a20f3c06f82ff05c5037e06f82e28b3f05fc321456f830e01d229bc7df161d11362268b7113f20db2226c44d023e12442c487da889b14dc0e08103023e070c66d855d0d1e0f3c1ea81c1089a0bac30c8305195511362e1844c8a6f14dc4fa856e8a6f047c248853716e220744c14537823e124429b8059130514de08f8491020616242e18c05089a157432d859e8a6b292c39a448990f61d22151c305054511360c3855d0d1e0f541e7807488832a6454b8895113e21f21cfca3b16f50e1e5bc88c917710e0e2668b0e823f2de408f8b270706125c58788391076338a1c1c11f16f21b9c57388391076338a08fc11f16e21bc219dc4f50f7907fe5608a06823f2de4081846f0bd20cec3008c01144227844a4891112a2253c48383d3023e0c140ff896908d2279a0ffccab00420f3c3478537070e016c1e481ff014a02ac1c141ff80b60d442f4827303fe05e42268ca8870f0f3c1e986e70bd211bc2c487f90dca0e7c42282b913ce0e0c2348cf6823f219444c8287053a2c0408f847108c625a4244844d0b5507fe2c4889904e6176c14081ff0c3e0e1a19dc5e908de2de408185890676125c24d84a5094e33bc51089e11292253c48383d312e20c14523844114422784483810308ce25a2220ccab079e0d443478535073e016c1e485f90812029444c8441089a2c024b8ca2113c224445bc8b7b107a1334441439f86a20f3c5bd83cd069a11c40c08b0109c2226454f842318dd0cee5bc81030b121b9c1cf8b2712e20cec51d83830572338c3aa83ef107219045388b1899f716ac66e43d38aae0f4c347446f8bfa11ba2edc5db050e09e219dc013002e0cea14ec3cf07aa0a7267cc5c50122119c1ff841e99ef00ec4ca4cf5936a26c44ef433b894e0cea679c173055d025e04b889899e32de43ad8a9d0c8133be0e085fb05fe224a14ec29f05392fe618686e48e5334ac3948d2897cb24fc156447f9252187c1d6410386f2040a17dc83308fd040e08182fb092e0d145bc8b27161e20e441d8ce28edf17ac5fc42fb85f61bc45b846339066173e5968cd885f72f9441c883b19c50b8e2d58869055e18ec04585eb0bbe0b8c36040df860a0c3c17d876f05d618cc2e780de90fb10a443e4be582061b9c2c48cd915ce175c5968b7917ca0d0432d859f0c671f141b689070c6501d62d58075055d33b65d382aa99d721ec3a441338b5604cc5804ce996f605fc51b4ce7838a0aac02d848299cb08841574145828a3392545c30505fe2a2a4eec2fb13b93396098873a98a33a9c32e8ec116a61ed478687bb0f8631425afc1a916bd2a2e43d876e8e472a2c3914ce394422f744f04ce1855e0fec02a83cc96bb06a45ae4cdf943a1b8a0e2c1c519c10a8e0c0834c81fb21cc07e429f85460a7c1574cdd82e609fa18ec31d19a3242c6444c7b9f3615d2543ca871f152f4e2ed861e97872de43ad8a9d0e652e763ad862a80eb022c03a4aa3828616aa319c4690cde061c3194a5f952e2a6463d4a478bc22fe2512c1a91739234e41183c711a523be2f3880582fe09ca3fcc35d17ee2f4c1e6476790e620bc3a447259bb6297c1c443238ace0c8a237c56308dd0c7633c88ef1571040e3b3879b1846040c40b8a230999040e081849b16f612445bc8497068e2c9c60085890ece070c4ce85ef0ebe16a45088851063a0de42a687990f36308c54b85af094e043439287f9145e279c4f789f70e9620ec33547f985020a1c2c4838d144a187a3b3c10309222de41a3849b16f6284454c8a97164e1d9c18282ff100a21f422e84288ecf040c0868c01094e12445bc834709362dec5088a99152e21445938725100a21f4214889f08b91c960e08cd08aa7113c3b3439f958e154a0c3c28319b904d63b481348207061c08185b506f20fdc19dc58912e2338428041878dce1c9430285a70c020de41a38589073e061c0e18982830f291c39286050b4e16b42fe86010ff20de42c487db067607140de82ab014a230c44c8187053a28845c78b410b65291e3788b70873f2de45088b271476214454b839f1846196c3cd85690bde1d7c18e82870502187c512c2f114762c9c1b689f70e9620f4266474b8e962c6444a84e2873f2de41a38a11152e2a6451d8b27100a0e7c41d883910fa10a4512840290fb2a5c54c89e7142a28942728b2f19bd214e5518f8a8ff316245268a1d13ce1f6c19d834108d207140de82ab010a1fe4419885305d61864182859d0c66006404b85bc90a711a433789a10c651fe623487f90b3e01645e1472586f2162445985010aa615a439285c30b1d1c963738b79164e070c4028347142228ec54c8a97073e1c94429836d08ba10a2392c76f113e10a433e8725148d0e7e4028749073e2c6443e889f09c6) (q (ReplayFast.packedGroup 6 0x740228235026200640558079008a006c051853d0a7e18145bb8567000e00542d385ad0bfa18041b68469074e1b141f181e50dea28845ba83df17822264049808901520aac15b866b1076099a11acb710d16119c0488a5a82630db4051853d0a7e01e42b380070b4e11a411a8141074e0a2c05185670a7e18142da85a70de22dd45bb8d0902610a2e5b88a5b05ce022c22682ae846b16d42d38047007a2dc43788113000e00542d3801f004602ac1558089195d028e3e28c01014508062b3801900362f82098c1130046185c1828caa822711a423689bd083a023c50940a3922624845ba4079920e1f12003c567000e30045ba81a90b0200ae51086a6800f34546898eb3005618142da85a71802001c68b807916f600ac1a3860516ee20cc66b834516f228ec05180071a2e0c446488b7b0056344c00384f3068a2de42cc8f791ece3c9c68a84f91e0618145bb86f11dde3acc7078b7511b2367468b83110f2e369464483711bc2133c6458e9f078e3afc6f38ddd1bde2e545a98f0d1e3e2b2c51c8f831f261d8c1c48ea71d76002c3d183b70f6a13d43de8a950f9a28ec1a38b290f0a20cc43a85450b5a3e6c2ba82fd03461b2c2508f8f1efe3db427583291902167427f407996e2340c1888d9d16ea2dec781834717c60d1419f8b791476044c648813116f228ec08980470ace28845bb81a91066270c3f787f5011a1dcc4f085670d4e01e42c08b7480f32de451d8a031676159c2f487271226243c48880790d4e160c1b689f713de2de43fb84e50eca058c3ab8809055a0bcc1b183051006191466341319f3623641b883110f2e36946448de11bba37d435c800b0f46383c64583bb16f62de451d81131b1216645948f6714422ddc41987f709f23de479388cf0eca09b45d98a9918fa32c41c488911d7e1ed40988eef09ea1ef46f38a950ce2142c3e68ea90cba3aec5a98f0d1e3e2b2c51c8f831f2615d417e81a30d9612847c78f7f1eda13ac1948c810d6e2d0a0d8c89f08b904c65018b3b0cf9044e5bc8b7719b6028e3d7806d8ebe233a003cb7503523454689802b0c0a2ddc41980150b6a169c2d685fd0c0201b400382b71222028c0d88b7119ae21d427885670de2073408980151a2a001c15b891103622dc437885b50b4e02ac224808f1379044e1558131080e1004224821f022614f438286f116f613b422b863d0ff22d9a098c1a90592271421d8131145e228408989bd01061fba0d8c0a30b6a16b41a5843b145e2782003cb75002a16b40038b710516030c15581b10d8503fe22782ad0efd001e3028b770de22dec2d6802b16ea20cc43a84f1060a03fc2278cd700da06a41a385b50b4e17f43008567068a0cfc5bc8b290402087c089857b0626001c3bf836d06360ab450089f3167608d4272876484032dec4de844f0efe15ac3fc808f0401085640a8cd30429080640a82ae81ff21d40d48833117a1a640548567068a0cfc5bc8b2904f210340b1875f0fca16f2078c07719d901b600a8d1516ea015c0518ba3005616d42d385ad180203c4036820104e501b65ba805303521bc41b684690ace0cfc3538a2f00da3412078c0151a2a028c2da85ad16e20a2c1a582ab087602ac07f8109011a119c0784d15805618145bb8c0116ea286441989e11226341c5bd87c7068a2de2689cd1316e901b6224806d0831344e6008d0e9a231fd43b94d0b8426342a687c58906f22482685c17304190cc65ba833108d92db65bc855f16572db45bc431b96521f7c58c40a3813a028c685415596f2055418d434b85161124685402b80560d2c3788b7116560db21a5c9130f890a2e051834a80572dd40d48605002a16d42d3828b122614f46878d110056244c23484be80572dac05587ef022600ac3fe82aa9a23169c2da828b16e2344404884149a23244c23484be9a1f111420e8469097d0a2e2da85a705161114688428b9802181430085fd0b5a169c2da8b751a1e0a2c5b84d11883a11a41b6428b96ee20cc43a84f1060a06a4279856706da11a42a78b6b083a0d242bd82af088605cc1454d0f8b6a169c4e78907144227942348091082934365b586249a1702ac15549c182c61d7c0f4486d860a0bca3e3cb2913910cc60b987c682272ddc41988751381005619c860516ee00540488b71011e16d42d68c0110da044c1b6846913fe159c1988b750352342430b83050b3921b62da8c0106fa1d1230bcb77110621b430b4d09907620e45ee87c4802b00542da85a706721054234836c97032dd40d485890d55005619c801494b72dc417389a11782296c01c8b8085c30b841304d078b022482682c7f9055d005600b801508421bc45b88b2b06d933fe17385ab00ea056c2ca4cfd93ea0db244bc907112d2fe65ba858900ba2fe2409c5e9102501e65be8605169101b603c806d087533de155848519df06ec56449bd937a105a676c07d137a32a218ec79716ea36746d2831c99cb2dc435289f9086132a603e8077082d08861108b748237267c5be40bf8892027408d80be989b0d1420f4c13872e1e5c6d28c8919610d6e5bd835b093a20625dccf93120b15d4482483190621c3a539cf7914e63dea579cb7d035215ec2acc5590a9929a62bd854c812f16ac04b4a0794d23e2a4b8ca290d62271a39bc73716e524e636a8cec8d5f1abc387484191ca21021ffc00d07fe) (ReplayFast.packedGroup 6 0x210651e8840944b16045af4a1b96ba2df2509ccdb16ed12262448b7693eb335c5bb49db944a2df2191c379064527162b38b7c93872aec5bc49238ace2df218dc3f3063502fe04680be91df343c5be488f892a2e9a0ffc88f03fd15862b08f14919f023c4de48c7803a006446448478046007c46447e3808e1f8a404c30504e5200e19f844513d91f962f585df04311e7e3408c608d5f1bbc152467b96f2058433d46938d261aba33dc5710cf507860f08b728eff2de451d8b29108d1dee2ae83488ecf1c3c05482ff0be609ca28bcb7d19b22c3c5bd84970a2d1d2e51d8ade8e4f1c4c53f4705957a1c62361c0290bf11ae6106844117151ac6489814a8d370d142a3465f89262b4232ac91316ca202a31ec913109d18665bb885f0ecd185e59f85f316f605fc5ad45b59f1e3f1461845658aca26322d6c08904b51616175894a8687067c2a24175850605d211dc48b055e18241a1823a8ac33c5c22a88c68443340c5b88d170a8224dc6d78db111ba088455345458c560ad4358870c8a7f0b545f38a828a6b06a45b9449d90662ca458a4147867e04840a389ec88bb0ce420a433580aa118212ec08f04b908a615787ef04520cd2229c5670d151136105820d00aa33ca220c20d00620d3221dca2113c1081e5e782068873023c214c449083109ae5bc875f165209aa200cc6d15410f8e5be8685093a0aaa1efc4e3115e2dea1edcb27161d0e262f18bd286c72df42ae849110150d2e24b8623161e2c9c209431f95ae0aaa18dc0870ef50a9e3af8b290e610a2e2ae8bba84eb244c61a426d811e2f0212fc3e90672106a11ac5d70b8a2c52118c2d50c3505ae563856082972df42b4854a81c717144d040d596e227fc32a402b81e623ac21c40078c0a2ddc60085ad000e2dcc06a8a230f8a0db44888469099a220c1828b7500562dec0bf8bf7081e038a098c7990a69038e5ba835b038a2dd45bd858102fe120c34d84fb041a038c51a40fd8906083401888f8805703542d38c010f8a244c483802b147604c207dca3b16f103562d68b75050a027c44c40d18d7e3bba067c0a9081a2262015c60516ee169c0038b730056058c5e8875f019e1d542da85ad0bfa18046008b750296028c41d88830e921e9406880930122109c376870e81a3033c5ba80a31076205c15c836d08d21f14483891317a2097407d801501a21bc459389b716e21c3c2d980a919ea23bc2208b7a81a32dd42ce836d08d226f403984150672013c2ab8312819f0bac3cf825a81472f743e2404982e6083406988108057001c5b9860516ee00ac2da85a70b5a17f43008c0117a22dd40a580d10b0614bc2c4858116f6028c5bb8a230f8a2444266888316ea241c48980930f3e15f404882ad0e1e02a43768899084e0054024868a8147028c5bb8a230f8a2444266888316ea16045bd857b112a227c1b6846914422b8428888a3137a1054189834701f6114c4ef40a396e203f45bb8a230f8a2444266888306da11a44838913144215f415680a3164e11044f789f7136229ac55e874a81470ae40518415068e0ce41a282ab00760e9c067845301562b8c4ef8ae514de31e440f40d18c0a2ddc0038b7314461f1448884cd11062dd418285a700562f4448985ad18020344049879f0afa1d2404882ad0cb62dc438785690aba02a437686ad0c8a23bc2138b7b0ca62554578896081a300ac0038b730b4e18145bb80d105d621cc12d40d18c0a2ddc0038b7314461f1448884cd06da11a4489802b0b6a169c2fe860118021d2432d85690aba155c53c89bd082a0d1c46780fb0625033e00a85948167029c44c40ab9066276a051c449137901e61418cdc80c711a41b6404f88422efc1554037816602ec4b9402b800e2dcc3028b77006e034403c85b50b4e16b42fe860118022dd418680a71132090c14089bd0626155c2bd802b14461f141b68911038a11a4051403781a201e45118a210f8a0db437189131222001c5b9860516ee133444183050b5a2dd42ce84690b6a169c2fe86010226006405580a3038a0aac027803711fe269c0b3816b01aa033c04889bd043e110c230865f0af61a2c580831300c60c7a039c9bd082a050c03982ae8147133405189a90ff901ce00c80730b790346068860516ee20e441d8bdd0f8903463788a23000e2dcc3028883060a01e42d38b7718022dc444a889f06da30143e28467136a244c4888b1904622d941a28a53069203440518159055508c653c8cf504da09d4214413196f2157447440a38572217c63588d480f3001c5b9860500f20ce40518883002e0044000800716e616d42d3860516ee17f43008c01106620ec266885f124618641be82eb10f61e7c3a289a104be2dc400a846719f20eac09e80431505028e00380790b6a16b43028c01014604c460085b500f20c1419c8b7506fa1d141b6846913ea15741d6813b0de22dc44d38043195504c65bc8b77060a2dcc19c800106fa0db43a2846913ea27bc4db8a7919ea15a41368231075a04ec6848b19054e09d4597874910be286c2de40d181a223a40468bb0814726d41b64079800e0ce42da85a70b5a181403c8b7516e60ce40008b71014615ac098841508d20db2098c0930e1e090c0548898814734245bb40798122119c20a406580ca161200ac283050a0f7c1ed83e3055d001e03c8567000e169c051853d0262))) (q (q (ReplayFast.packedGroup 6 0x33141f184a5094e17ec5bc849716ea126c5b887df07121c1c1d982a303f60834220802900be17e403085c50b5a168c0348b5b02d202ec0b3846508be176c4ee85e311d91d3642a88e10a2618ac2a288a313c61d34489865311591dae5bd88eb143a2dc438b895d193e1d840ec854510aa227c3b548ad83662dca3b5c8a311591c1e24d8b7b11d62de424b8a9d0a261d840c08583069a00a420785f887132df41f182bb0582096c5bc849716ea126c5bd858907122a742898181174e00a420785f887132dd45be8589198a0f8c25284a7143a17ec5b887df0e2e0aec160825b16f2125c24d8b7b05860ecc44f81fb06f2153438381810546168c014845f0bf201a45ad89dd07111c1e28988a30ed50ece38383b3015200144708181088229723efc2c104b62de424b83e316fa126c25284a70bf6298444f88950ce62dec47587df16e2228c1b64a61998a2df41f184a5094e28742fd8b7109362dec24b825b16f20b0415d88b911d6199c40f87590ec20604446461794c21ae413043e396fa2dd416182c10576337c59f861716f60f8c014848299bf125c58688391076028a662cb7d092e033406585f915b62dec584873510762752624cd1719a507ae011801f16e6056c3f781ea87570f3c1d54bbf8122171422e4b0990721cd2446c6730b060d323ffc83304b62de45be86c309361f1c5bd46c3892e1cd462445a38302168c36182a28ed728744f3450b8a16149c35d45a380ce01a4035820d08822d6c13e85a301a603c44de876b08291f7e3ac8bbf0ec111ee141847a84b7096c3ef80c700d6019c5b88a1d15ee279c234869a8fbf096c4468a1d15d6337c4f3891308d22df436a8027134d057e0af8b088b4b17cc2d2412b8d722042016c12b005a0aaa1e9c7fb141109965b985710ffd096e16082c3111a2df424984950bf62a8468b81231a021e5c5b88963063a0c946f0800b0f46174c2488f2709163de47e28f9b1e060ac42798e9f04ca2dd46ce8cd31bba2fb437887b3068a15b412d8b7d0de20d1424a8bfd092e0f4c1a28b7d057201ac0348067082a14444de845f097e111c4898bdd0a0a1d4c2d0818113b90f4e36a8421004e0e945c7425b98160e741e38cc500d6019c5aa825b0fbe361c25d84b3118e0f4c7b48f8b0fc533161a28b7d092a2ff436a8421004e0e945c747ff8ffe2dca132c88d17fa124424b82c105622dcc6128cc502c201ac03381bf04ca096c06982fb19b711b44de46af96e221d434c88310d5e1b8a029cb7508da11040298587043e25ca446ccdb12261f123ffc7ff0fea11b4022888c99df1a7c1524ced8b06154262eca7711ba317446448fd8aba23f2268c15f09a11fb623380470fd9113610f844c8f3f27cc3cf4ceb812629ea2aac55d0b121552673c3ad08d2339a55dc7fb157530fe2338c3e99cf0ea4025868f0e990cd65ba8217066932a62e98161011e32a4132479f94021e7a66ec44f15bd336e16082c31599335e48384be869f10344084337866e0d3a14cc04505312b365668b7c8ef30c1417f877899a736745ba8b711a02258c6034be7838220745bb44298ace0de45f34203811a10a20ecc2030e12076415a424b8652092a663cd110e7132de0038b949353175c59489a9132132be1a3834516f2207c51d876498fb0a4c5e24c798e6a2dea624c81b16f525de75d8c8112ee3b225abc37916ad0a4e6248292823f047c5bb4c6b92261f12630cb730ace084c0f24bb99f061f3c5dc43ab867e0eaa243c55d090d316e234836c81fb2dd45bd817f0b020d6c04f81c501f92cbe5b9803d165e1b1439c4c2596e6159c36a816118b51f8e77784f918a111ae2358564836f1f8c5b94099836e0dfc04c4ba5860a2042406ca3b15b11c8e0b58722852720340018293055d0046064803b002121665ba820d174a083a367c8dd184a2322076c0ed0d9e21622adc55b000615825edcb7303523322469c39d11a51f7e4d08bda81c70244071473f87d62c3a04ac7df16522c3a041c083012a1cfa61acac300d91b4e23c86d298630b5416745a18af6161c5c3413b82761682316c2ab0daa18b260ac0a714b9304e4898907180b159c02381408b4f175c2d38b1484ef02a413b4be39bce1d8a5f0c84709fd2f660c6818b13a92f4e0378898977f160c1514b4389de0d32036c06d16f12b7e59f8adf18522c324bbcc81168625dc7634bbb89d62ece27c8f1a974f2dd40c082ff0699261e24b8a3b16f219544f04957813e32da42bc63b016a215a29bcb770a6e2f5c4c3495392ae254c3b04a1f943e268a5d1c2d5059d2e565be8581093615425c5c83310ea205a516cb7d13b6037c5b9400995aa002244bca21112d0846186805d04210026516800892372dd42c0891a8ff7012c21344a9850e12a2292c37f0ff512a629284a896bf2dcc0ae82130e6d1a5634a86ad0e1d1f665bd835d0fb1247e16b891e84bb174c12e4b5d868e0e92597cb73007a2692571c19f033a1c8256bc41d08d2278a2fac0070be90b1e1758875058d14fe118853e86e30dc46d78325063236246c38bd91b610dbe025836e88ff0de423f444d889a2dd210ac21516e52b1e6738b74957730545b843b98772304a008c01119dd29ae6758b768aa7064c2a9458590f61612153c2a716f1296e5bb8895110528f66838b7c826320e409846ab8d562dd251acd0b16e9) (ReplayFast.packedGroup 6 0x133438b862311460a9c605839d078e1edc27a87bd152a374c5ba858909f23bbc6f3866f0a4e1aa435d8ea70cba2d4c7868f1f1596041c02a844109062e0a083c86915060f042368351067e16dc62c8fc509b2208a082c10d0bf50196070825b005a017c78182c30576041c0168d1706220c743cb83251bc2096c5bc80e1092e16bc2f9849d1ba6133c31384e91ef23f14793800b0f4636745ba8f9b16fa166402f8f031ece0b0c16082bb09da3a7c3d980651d6616241bc854d0366155c2b18d870cca379c29385df0bd62ebc1ce83c70fc61aec3548cd30a82119c06d8daf1b62087c11281050979019668b8311063a1e5c1928de116f2125c2d785f3093a133c00587a309da3a7c3d9862709f23bbc7e28f2700ca2dd2083cd1706220c743cb83251bc22de424b85af0be612746e984cf0c4e13a47bc8fc500161e8c6ce8b751f36379c2938baf073a0eec08385af16f217cc3138497093a13e47778fc51e4e3e6c5be86e31d3e0194759810b8b120de44ed41079e4e345c1888b790b323d9c5b98d870cca088435486bb11221f8c74f86e2820b11c45c3406589d217cc7b38b791bce21a45da8baf073a0f1c75f87b509ea1ef454a882315963c7c7868b531daa3b1c76484ff07ba0f9c54e85e314b900b65be80e1092e096c5bc82c305820aec15880c5019a032c5b88adb00ca17cc016811715420afc0588b75043a160c29685e5031216243a88a9d152e2a6c408874709da014c3bb8911073604244f288a112ca00544f986631309014e335819305c500b612d8b7916fa033407080cb00ca17cc0628b7115b60b0c16082bb05622dd401685830a5a14ec2c3857b0ea206042768109088e039c4348811002a2c04090805302520aba016c25b16f22df406680e1019617e424b80650be612746e980c51a020e5c3cb83251bbe0c742678d9d16ea002c3d1805f16e22a3427c8eef15b63c9c7cd8f031ece0b0c16082bb09da3a7c3d9821d005a2a840d9854d025a04345b98d870cca04142f18a9d15362a7c085820509fe041c4638b4508da1b3c4f6839506e9041e2a08be3073a0f1c3db84f50f7a041c0878a95065e10f40fd844919c23aca094c4730251111e2bd858708be30aa084c465131904161a68441020a04241978c14843b02c4085834c80cb038402f86451542045c08386b080672dd402f82bb0da6032c16086db069a118410280b1005a2a84019812d059100ce22384450886112410e821f00ca11b430f846500660e9a36dc105021210d2358c10f086919160588b048bcb125c2c184e70ec1178e24b818109de1d622d1c5e904e62c1465145738d5a1c2a154c2a90e3a297a281c4e709de0d34339838887c711b419f8c6e8783200c623434b90d2311c236833f12120d2a1d9c475170d0e26384870d015220221afc5e50a0503865ba82c3058203845be85890a9108e61f58112843732ec58741d586ae20020d8c5f30bd22c520b8c17304262162073c2851021038616182c101c2241c66b8549124e0752070c05f01c22dc45f98b7b04b62de451d80c51e4e340c7cd8f0305860b0415d82b11d3e15242c180e708ce05c40d8809113c21ac4488890f099a2c3466c8a710bae2d344c8816314d907ee7e28be311a507562c1896483633f1427c8eef0b062dec5bc8a3b072e1e5c192800b1a2e3acc7b3825319362a743908d9d063a301c6f084cf17c61e8c3d9839d078e3afc3da84f50f7a2a544118acb1e3e3c345a98ed510d213fa0b8c2c31975039e5bc8a3b164e20f44f086b1122218f45ea84cd16e62c6467881d5056a1a5c5ee83ef046630ba070cb7d05820b0c0fd85010b0e152c0b881b117e62dec1af814b018a0384073825b16f20aec3788a3b16922dcc43d89e11222243c266821b16e6158c5f98b7b04b62de451d82bb057e14242fd818104be309c408421b8cd60b8c4f386d70db6099c11c86ad0c8a075440f825283f7244c4f041f38efe1c4c0fd41b185860b042a48d01072e1e5c19281f312c6345c18e8de10586096c02f8f03099e379c00587a31e4e3e6c5be8f6716f216045bd8f790b3213b437881b114763a7c77787b309f232ec7e289e715b2288c63589e1140227cc5d78b4912220e745b98d8707060f1c58d8c511b3a2a1428541f39a020e5c02f80a701963c9c3cb832500163e6c7598f0304b63d9c5bc82c305820aec6f388af16f613b43788a3b1d3e3bbc2a484f90b0607cc1618cba83e73f140f985f30ec22a7424e8dd30a4e11ec6ef87a909fe37cc70387b30f7213d43de8a9510462b2c78f8f0d16a63b5475f83c7073a2ebc18e41f38b0622bc5bd8de70f2e0c940058f9b1d663d9c5bc87f9160a06040bc81f104a60cac6ce831d1b5e2a746c38de1099e13fc33287a30f6615043dc8763191d076648784cc80bf2dd402f82c30582287410d8b7b15d6244448781d90586017c65d41d9930e2cfc2668b0c83ab199c0ec895d10b621540ea81f30c5d07660cd866703b2257210dcb7d0b0215220f4c045042e1ce205ec0bd01a607a20fdc87519dd05a630d85670402321c157416798860f0205dc5d10ae5017e5be805f07c6126c59f8b7a80c3086c4128b7280bf0aec160825b16f2125c66283e316fa126c25284a70bf62dc450e8b7b05861f7c38b83890e0e1dac2c18ad507661d340c082b105760b0412d87ff16fa)) (q (ReplayFast.packedGroup 6 0x28ec082818d171e1b8c16082c3000223944f08911099a203c0c88b7113e6280402f8223127a3b244a48eb3128e3a7c27c8eef1f36048c7938b7d11be2dd478182b1068e0ce419f89df16522c6c33788c90366034c25385190c0e2a840c08717071200245ce8862816b00cc10d8cbb03662c6c5868b3b150900ce0c68b8f00be264412d8b790002038447289e1122213345b8808f00ce28ec111893d1d92252475986e31d3e279c27c8eef1b3a0dc40058123063a37843d18f9b1e4e2df45ba80f31e060b0c16082bb017a00cc0c68b7d16ea0b0415d83eb0bf227b4014802714120e944348a6303e500ce06980b510d204b46248113006614b41a441f38a5a1182069cd9d06e2002c091831d1bc21e8c5ba805f1e06096c16182c10576034c05a8401189106ce27c8d9d06e2002c18e8de10f463e6c5ba863d117e32ec6c38c730169064612d8b7905860b04158809113220d1c19c89df0bf630340b180af02961cca0c6c0e1020a096c5bc8a3b00022df44728b7501e60b0c1608b27151a27845b889131222032406384cd07062c642fc8a6f0a9628445a5834702c61fcc204831e831317e465d412987d617144de4105820a2dcc5ba82c3007104166ce837100162dd45b988d91b120c646d28c891bc21e8c08280c51a020e5c6488ddd17da096c0948be3073a0eec02f8b71151a13e47778f2700023c0c7b382c31d66268c74f83c71d7e1ed427a87bd152a3e6c4f088af127a3b240fd415396e6085c0228630825304145b98b75000203cc02f82c105760ac42f483eb05921b6c22287f508921b6415780450c622df2086c1f316e1041e6e985270c99041615882bb05820b0c12d8b791ece017c781800116ea3674070810516e234045b988d91b120c646d28c891a2e0c446488ddd19620dc46f08bed00161e8c2768e9f0f660e741e38107021a3f1437884f916fa3bbc4b18f270b32379c069850b1ef23e6c628410d8de213e477784ed1d3e258c5be8f271a2e2dcc46c8d890b32126c7bc8de70a163a9c32e8ec116a61ed478684f50f863c7c54a8acb0f9a28e47c18f93021a252449e8f9b1d663b242ba8ebb05fa320412583ae821b2dcc5be8567005a16a437883eb13ca2054089410796ea2dcc161863d0f8904165ba82c305820ac4063810716e62df43e280c7019217e45ba825b16f20b0c16082b11226241c48889cf02520412085c0c70bf6108419c889a820f2dcc2a4832b138a054a070c2bb058200040798b7d16f62dd440c80d396ea167c03480bc80030b0415d80e100022dec5ba859f00d22df405ecadb0052120a05acf671bba2fb43d981fb0f7230f2032c881131500e60858b7c805b02f405a881080032dd45be80e104b60b0c16082b100ca00b406480c70bf2034c01c800116f2041c5be82bf16ea14cc094818b0805041e2a68c6a800300040c6818b19c5039e4888382800300b407080c70bf600045be80c90bf2096c5bc84cd15ce039a06ec5d70122105201ccb7d0192038406385f904b62de416182c105760ac42c1852d0a76162445084af1222243c09484cd0bf62b9c08680dd0d1e119c61f80390695034e5be802d0192038406385f916ea096c5bc82c305820aec15886730cda034c3368b7d005a032407080c70bf2096c5bc80b10bf600042668ae701cd034e486888d069a083c296853b01a6335c483810681a704a42fd800101a613345734129857e02bc3358c0d1076145a069c467021a03741d6825f0892298c0698810820f249c4b240e788ce0004266812d01221174311402d805a00240328f271a2e0c443cb832500160c746f087a316ea3e6c5be80e100be3c0c12d8f6716f20b0c16082bb05622dc46698a8d09da37747778e9f17da13e43d981071d662e3c4f389e1144631ac50089f31222133431180e7032206243398667129a250476487b909ea1ef454a812903f616dc0d9859b114621c440f889503fa168c43587fb02e6217c0898b73042e18c20d9c49709c21d840c08233081e17e4578834d004e1d942968b5c831327cc5008c6b0012125c38b88a3022e2b3c4ae818904de25d41388503126a18ac36686c916e61d6c3b482490e81062638b895d09c21d840c0876909c632841c440e7805a288c4f08911099a2dc42768b7d18d6279c5c781071d66017c54684f91dde345c669800900ca3c9c188831d16ea3e6c07084971e06096c5bc82c305820aec158866b0312160c5ff81b31ece345c1888797064a37846ee8bed00161e8c74f87b30b062de424b8bff1bce1d8c1ce83c71d7e1ed427a87bd152a14b415c80090cce250476481fb0bf2009c1d28347021e17942708af10302277c0738b2e83671c5c45185e509c206041c486c70ecd06264f98a0116fa31ac0048b7516f215344ed856916e621ec0c486730cce25341a68461030213bc1298a990b36228c40f858b112a08b43b6418993e62804004849716f21c5c45182a70312060427785e304a62b3c27141898c462dd422088111906090c1a5412989ce2d0a08bc4e317122c6c58c410f9402166c451881f112a15ca083c06516ea00b47cd8b7d01c2017c781825b05860b0415d82b10b120de42a689db0ad22dcc3c78d1706221e5c192831d1bc2334c6ee8bed00161e8c5b884ed1d3e1ecc54684f91dde002479384971ece2de45c789e713c2288c488894f12a2) (ReplayFast.packedGroup 6 0x2b24102844d069a012c3da818108021edc3578699117a1304377855d08d229ec3538c87092e0abc3dd807712bd1eee5868c29162d1ede2278753014510061308b75001e00342008b728f6b2dc402587fb19d60dd23cbc379067a098414a897f16ea16242824295814a0fb447841cb813e177c14a827880a3072c028478f96f617b418b8b748f0f03f42cf403196ea070448e803115f51dfe0b1875f16f217045e8476d907629aa2d9c0150b651dae5bc848b09951da66168b78872f0e5c55c8d9d043506ee0dd82d710c1081e1038b748ecf2dcc2b881e485e30bc4580444d889a2dd23b1cca70a4e2e4a3adc4eb0ab63c6a3accb7500ba0c1c102474d9a2e258c33a47459912242c188444d8892111422647418d02138c58a47399796242c35447378ce2312a1a5cb75060e0d2a39ac3eb088d179e36984ce888f179c223473384362f2a395ca19138d1c8e6f385270e3b37bc66a4317862e2dea188c3111572367464644ef8cf231a42778d8685831e8416046638d9e1b4c3d184cf0cc5045e51d8116837319740dc470b9dae2d4a384ced716dd1c1e76b87ba843b224410e46e191223b021e3c3c704391b6e1e38ec086e30dc46ef46d786e23782005c37100150c961928dde8da70c946f046cf864a002a348c9370d211aa649b86a88cf324dc6ee4397872e19e2285c3970f2d0c46188867887730ee428540fd814a03f2366c72316f106f624588fc812f006404b414f837a053a196c32d16f90e761ce8b7484e3007c13846bb996e2df22e4cb2d135115965ab8b7c86170c2c36944a98b9212a22a9cb3310ed11ae174856486f730d45bc42ed85da11aa008c37b002102ce2f980b286ff063c2a9404d819a0dfc0e5804c822b19cc18281150e110dd61ba8b7081df0d4407746b1944a2df2346ca210001199648389248c5b0edc74f89070f89185e510800086b336741b883270c2e383c1ac862d19150b063d182c08cc7322c1ac42c185820d62316cde1099d0ede1db8d8906320c9431687b3099e362418c83251bc20c9a1dbc3b706e23672322cde70a4e1ea21dbc00b0cc6374c31683b70f66384431886451bc1198e6ef87a3099e1eca18ecd1706220c7232ec3110f2d191618e831110660e5c6818b751a2e21cc3788a2113ce1b5c322899316f119163af8b2902821034059463783820b5c302886114420002318cde70a4e034a18bc17f062d18b66f3800b0a4e1ea230ec3250c2f002c6f087a283ab0fa40ea4615882203da307c85f14362dca29ac0df0a690e861d08e9e873f1b5419b41b1836217b41cf43a389fa05141d1460784321cda207c18116ea0bfc20745b19a561cac694459197fa164436a43ff80260ffa2d1c083055d165616f87e08b230d1452945798122274a2b9c4450d190e362c3838c8ab31e34577455590ce18b22a5cb7915621d5c53887308a8f0c1417f88828a83008400c82d70b56022c36042a9922627a20b6c2a909c9053e0a7816d094e1d0a299c527178914b6777878d1765147624b85488a33070c2a645039f163e3455b851d02122dcc277c8d916e9139e4dd8c80897b0a142248956895f001c528448d8c1e2dea22ec9071081111e2e28007093616e21e8c60507a1106e6408c1d17de1e1a129c30f04a510265be80590c6d1006155803d19ed0ff6044854687cf2dc4048846705ae25ba1f1c379038215521eec49b0c0a0d7a1cec05d09b90e6e1738614872b0bec6228adc86fb0244308437592021872050c0cb01410d7e1f5835e86972dd402e890c840f081c1a6432f94722ee2196c5790ab101f603e807708350c7e0ad859485f30aac1ab843c85c720ec38742c1899e322a0b8cb75034a05c215dcb7d0072300447742b185f23252153ca2113c109c600c8021150509be23688cf055d09865108000849717a412542538b22291a125c3eb087d09260b88b7483d307a45b9404980922dd2119cbab16f908b651d80aa84430fcc3fe421d8f6a1edc5f78ebe84370e5c33241fd96fa159c5ca41fb96ea05fc24641f3878e1ee475f84f5065906ce6d28c8883230df43a2418d94761cd20a0cb290bda2dec51d81b0825b17cc2d88bfa8247110447c820c81df008c00e83e281db03bc0a080ec821f30cc5b8410596e218ac37040e195ea2de206ec9070a35034e6f98e06816b2abc5598b8880a72c9c607403387d62fea000c00112262782000c0e1020a096c5bc8a3b00022df416180b514ea29bc1f7810f020a096c5bc800101c202d453a83ef14de063451d82c30066041412d8b790002038405a8a7507de028c082825b16f200040708a7507de29bc51d82c3031620ec0298b19161a175c1f585b901a500ce051818b1076014c5c78b19161a175c1f585b901ba00ca087cb710192031c201818b1076014c58c8b0d0bae0fac65e4109968a1b3a069c00101c2096c5bc810514ea0fbc5378a3b02460cfc19c825b16f20384082800116fa2dd4079805f05860b0415d82b10bae2ca40878aa102f202bc30b8b4d04c214b41fe840705020a1c08480d3176d043e59485d714ea0fbc5ba800910d22a0c00189e7021e100a091c0a310762c62069c4730b4102d60c68eef01c2041412d8b7902463c9c51d800111ca017c78182c3171e1b8c4f089e71d3e252449e89111d663b24266880f03222dc450089f3016a279c070825b16f2))))) (q (q (q (ReplayFast.packedGroup 6 0x29144c889a7012603a43fd41ed8e0227820e8cb79147628044f988a309c62af439841b596fa126c34141ab814e17a444c4037806e1c045704037835600dc234836c806f00dc182867302f62df20d5c9ff06d905ee1f483ed07d606ac1f6881b02f6108451e41ab96f6203466c85d702bf2de41a2852502bd05563e68c7510ed053e5c98c1a806f00dc234836c8287012c20b40e19476127205cc6cb1f36128201bc03716f901161a285c1083900de05c8b29006e03841828673008a2f3c24140e196f6336201bc037036a01143fa80b901c22ca45e781d1000e1f8c0a18b7b029e06ac2c181ed068e0cfc3c287ef05be207c65789790e5a1d5c3a3893b02aa1dda0f6c7f513d906ae0038c6b13b50556190836e829f1f244f6834700d9050e0038bcf03f903861a289ec817301143fa8b79068a27b2022cb7d060a19cc0d4851516f6011440681a90ace00dc02580b90f5a079205cc3050ce606a4230803713ea06a45bc8ccb16f20d142b386570a7619ea022c3050ce606a428a89730302159c01b804b036a156402287ad03c901165bd856703520ff459488750bfa0ab41168699117a17cc0f2877f019d00de022803704b2050a01bc0b90356038418286730a2a2dec4068673060a02e40d5820f08c221d4022814f04b22df45bc83450ae20c143398417006e2de41a2857101260d2429d8b6d02aa108201bc03708d902e602280b904b2050a05cc9f510ea01140a780e1034a0c1433989230a2a2dec40683050ce6083c230825916f20d145be83050ce6105c01b8b79068a2df4049846d069214ec29e8b6d02aa0caa01bc0370172131a0aac0870de6109a022c04502aa085c1098bcf0fea050c5b384df16f22df414b830503da0c14339848283db2dec51d85a5013e09e20aac0e10b920c143398155035614545bd8cd882ab0384182867313ea06942e4851516f63362070cb7d01c217140a1c7f510ea10643b980930de6109a070c647028606a42b381550ce60c142e281ed083a0cfc1a2834708c215ec2c3851508722dec2b381a9060a2ca4070824f19561ebc0f441438b8a234c32381a9060a19cc230857b0b0e14545bd8155082a10641a381430892159c235821483db101c43a81a90ace19cc182814f08c207b429e83490db211b20f6c40703da32ea323c9f50c0a237a2feca3f1561142651f850882ab159c43a8b79068a1704469849102aa024c0a78d0d0842021c379842687fb2de4248867a829f27fc04986f30dd101165be80450ce6191c5bd83fd029e203221cc80308721fbc0d589c10d36093c20c41ed8ace24241108255049e1cbc2fc414f8ce60c14022864716f60ff42b381ab10ea200c2e284390fde11842c3857b0bfa0d1c1a2833908d6085420c80930122022412a824f0dbe0a640f68113007a053c15545fd9006171421c87ef0ace21d44848093049e2704594884a842b06ac34d8313042a1ebc59480e088d717f4235469b8fde06ac3d389c1042a0ba418943fd8ace06ac5bc834513da1fd433d81610d360ff412786d50e5f00f40f6464783560c14241404593ea06940228b7b16fa0c143398482808b01144708b7d092e27d40d2830510ea19cc39788e5093a2ca42f986d9122a200c467863b0ebe000c14c8647195e095412b841491cb2de41a2825b092a124c04c83fd0555238602289f516fa300446fc1a5060a2e8c3808000808b01145be48d3868a170420a4045860a0114469804513ea069443a872f03d5234e33d8a3b093a17cc467c7db078107ae40a880303d617141374045860a011446789f4808b27d443a872f11a60b0c401867b0ebe2ca451d86471096127404988bb0d36330414a8003008a1084657895515860e92469c9f5034a185c61848cf8c0a32ea462cb7d000e124432a89e0917717cc2ce863a81bb27fc06e48ad8d522f1474f8c4b17c20dca402c30d10091dae5bc86090ed522865b880470ace301463b83a68c93379c29386488eb71d6c7b6489187ae31d2440c5270e4921de7868a41120921c66f788678a4e2e4a197cf0d0f7e3c7c54a8acb065d1d8e6e987628a5b14b42754863892e122c63c46bf8d7e3c0c784485b8122231220bc41d1466105c5b8809308d221d436f48598d2a047a42acb730abe2d7a420c07b17a5209653b88c8904722645ba46db9d4e1b6a020c2e702c2157c0d4804090130fec0e589288beb0fac2fa44c386360aaa163cb7101260b1c261466593fe1992400cea90ced1ffe0c089608ab306540c980a28a5b156429647fd87da2e323f9c46913d1196e5be865b180214623f1c4971476152453e8b7c8e232ddc24c8bd70e210c2e2f5830a8fbf1604283409b813629720e3c1c716e91f6e5b981a90ace20523e1cf8b156a3e323ddc81d16e91ede1ae85ed08ee2e5a3cbcc8d17950d4e3f087cf0faa068c0c185751f263e0c7bc8609055e0d4c62c426d850a09b23c7c10917951bbe63a870b17de3aea357c9b51ddd13065bb82ff018e1dc2200c55d05161a2c2348c9680a301442c48b74870b117c45d405180a21e5c5eb82610fb60a5436a415f85561b545b6405189822dc426a8797070a100413080510566174c0af8a830aba321c234836c89832dd4006801088030034200801116e910065b888750f2e1814419878f0baa09841c28051056e0cf415e8bd70bfe180c5ba858900b6) (q (ReplayFast.packedGroup 6 0x1754234815e845f3e6c197421796fa2dcc2af84f916e221d478181d31e4e085c197416596e20372086c2ad10be059206ac10d10862dc4086869901aa15642b5410d90662dc406a810d16f217a43af88750ab22ca42b580cf106104362578b7c81ab13e4680850b1b3a369420586d316e623646c4821b18d22fb436787a31c1e322c1dd80d51d3e0f1c10a8eb317422df42b381a916e23c0c0868b791ece16641178eef09ea1ef418b8ea70a2e3aec7868f1f076a2e2c7cd86bb1ef21f347938acb14723e0c7c9857505fa068c36584a11f1e3dfc7b684eb0652320430086de845f1bc45b8410d96fa001c52840d5842a241c5b88b7d000e163406a8b7116fa001c4838b730352124411740d581aa2884373810c845f0fac5b9884f14160e4c1c880450fea1d9a10bcb7309ee299c10b822f0096079210acb7d16e221d41248353042a2df44198058842b20cc15d8b7d06f22dc412480df07d617a419a8b790ebe162443a8489102e1e6432d845302d6158c22688c30152001c51d806d117a10243118347042a09a456b4353906613c437a8be7060a20345bc835316e212b434c86bc86a7260c1bc8497161a0d4c1e783d511750d4e1a2855d0516339c37b8a44866b12bc5be42498dde1bcc3778833072a383c680850b1b3a36942058b7311b2362410d831716fa06a42c48b7110ea13c4182833504923f143fb880d1e4e227c27c8f031dde34042858d9d1b4a102c369821b18d22fb464586cf0f460eec10e84f50f7a11b47cd883316e22df47b48a9513060d1424b848b1ef20d4c2798b7086a73a7c1908f0d1e3e2b2c51c83531f0600843e989051f263e2c42984b10d0209ba379cb7910191bbe15d8b728c832de44288640878b23745a283c48dd728544f889e48dd32a1c3e18b88865f087436c84f5065d181e2e286068dcf24ac22b46df902a32aa303cb7305ce181a36cceb3197e145a351c09f0892230a340c73f0d021e7c50a89e68d371c4c34f8aba8d2b00ac373468390da28d233dcea91d76139a31bc6b71841181e5b98047198d10de1948436851337f41448dfa8c03008c010863e835b065c0cc8c1e833f067c0d68c1e8b83006400d863e8b47052c5be883300b1154e5bd8b13103617cc27d451798ea1adc190414b829620cc59487c51226145a205ccd1072d0f1658588c8869f3bbc27c83c4840727f42a9414b8cce080c2e086010cda30440a58b7d0922125c41e882f166a2dc42f486070bd22df42538497107a20bc59a8b71008e168c28782ad0eae102c31b887310be1d4c09a870303020ad418286a3069d18de5be875708162dc42488497166a152a303cb7310e61d7c1c38683055a217c3a9813503020ad431b86a30e0610345d2414b8406180433d8b730ebe21cc41e866d105e2df459a85e90d062114156885f02960704509414b9822052a2a5c1a90ace011c2338c6b180a0e941a387850c0d143e5be81a90ace2cd415c850f084202a44ed854b03ca21e43af86828a9707c464e414b94062314635814b0a951a0e34e850f081a319a33dcc6b109d07365be8379039918065be8b7b036a071c0d481c114262dca101c667165218041018b730ebe2df45b88467197620cc04885a9132232bc34a86370ab2047a323c847154d14ce681821b179614ca101cb710b822df430086731822168c5288b2918d62df42ac8a3b10660fac0d481b50ace011c233880b139e301445285a9068e080c3c287ef10f227340c0897910b207920f5c1eb1015181e15a82df0fde0792300cb7d16f606d40d48b730382071c50945fd8a8e2dca2f2c31b1bdd131626286068b83241c15345a380021f9a2c7cb731b0e23743cb458d906603a401b8b7d0ae320fc0da455582f21552074c4f301d114563ac85a289bf106c77b43c19b4a1d1218bcde7062d0c6e33c890b18d1083e2488acc83fb345c1888963076219742f3845b11b2361c33c872283e7179c3318c8b03e507ae2f2854c839b083c5be417b86220e5c68b831b1a0103a65bd81eb09be2dec01b81eb16fa20cc43a84f107820af45108833072a203441985d5068a0db423489910126157443a803710d6073433989e11226243c4d380e90ff61bac45e844f10be07f45b9817b1a19137e5bc880c878328840f58b7b078227845be81eb10662dec4c38395121e19540fe43c196f220320fec913068a20cc43a8817006e21ac0e68be70ce6188c52281fd0ef61bac45e885f16e61b640bd840683d71bc40f5800716f907ae4198515006e2df426f83c10ace071c1f5803710ea13c41b6846903d5145601b8b7d09be2dcc1e0c875038e1e642788b8b06da11a42f483eb0b8a163c1e08a2113c2100c0008913057223fc2fc44df906600dc43a886a893b0bfc02f82ce88d720cc3e344619326314a22dcc690e4500de419803688a718043b744399bde219a203c46d08390ff6640870886df21d4592898a869318fc640408788ce021c469432b997e2242190cea7039d0c5e6348870852f31a4653425988b62322116c677083508565b9885f17c9076e0ed84528427376c38e420f8b1228b2103cb7b0bda0c5a0f6c17f0b1a081a0e7c6e10ddd00de0f686fb117a0c145be80590ce6120c5bd80370e021bcc44a889f039e113c5b981fd16f21d7c59480ab03a2279a0fecb7d122621d41a28907121e23146278cd90bae) (ReplayFast.packedGroup 6 0xb417f84f91b120bcc18c8d01072e179c0d8849301d6244c2b380510a9a0b3c169858715e63e6c16e8b7b1066125c22c8b7101d2080c74f8eb3068a125436786d30f4621d41ca8eef1f8a3de4781802b03fa00f46808d8916e22df403e81b116f62dcc43a80e905e6379c18c83970bce096c0288833092e1164101802d01d6244c2b381c10a9a2bcc01581fd1a2e3e6c7b486cf0da61e8c74f87b312c60e547778fc511b23de43ba80931b3a0ee410b403d855600f447f81a71e4e05440ae81cb01a900ae2c38b710ace0d1434d81c1114a0b7451080a701321b543ba8083058e0ac4049804b062610040a88ae50bbe00ac4ae40eb80fa2dcc17982dd16f62df441981b1092e11645b880e900a2080c5108009068a096c2b383950382115c25f846913e62804185852511e61c5c36a87411156029417a8acf0516282429d804b066203aa016cb7b00fa2df45b988330362125c179845916e203a427c8d89063234041cb85e700a2080c74f83450ace0bfc36786d30f460e547e288d903820acc793802d02a63e6c193821b1b390c9e7598eef1ef23c0c22d8ca901a9080e510800916e2241c101845712560dba185c099052a1b52179c07d04fe2df4003807d16b22dca13fca21000104ee09f813a840728845b889ff120e115c496896d040507a616b868d10c106c60d88b7d00fa07040f485810a9107a65bd81e9036228ec65d8ad8836307a403e8b7d057a20cc59481b104fe07a45be807d0c0a203213fcb7b103203f42c0817f06aa09fc01885aa84071c641ba409980ae0262022c313008903567b487b3078e2e8427a8c3901a907a65bc81e90caa1f120f9cb7101b907a65bc807d16fa28840e0855d03d22df45bc855d000e28844198a4519b219fc12a85c883d32dec2c086a682ab161c18540eb90661a542d2841681ab3da45bc863f0fc20552022c45f008901f6419807d16fa206c0f980d510e601f44198b7d0bda205c3c340d596fa080c5b980d5008e159c0d481f300fa05fc2f68581064e2dcc0238567035205fc2c08833060a2e2c17981e9134a119c1d182af011a21040754327888219a423383a30d120aba101ca210dc507ce5be81f3147601f44198353000e2b620f9cb7901aa264c03e8b7d10660e5400383528297122c2f683550a1a1f7a067c0e90b4501f65bd814b101a2dec0a58a3b1066033c594873f036201f43af887301aa156440b885908ce200c42d859d0c76000c657414b819e03544c98b78819f01f4509879b10e62dec4198b7d165a18cc00385e90ab231ac30c836315d21a745bc875f019d01f61c98eb304063a7c6c4831910660c9c2048b2916f628ec0a5873f09f23bbc2cc80d51ef2383c5be8f031e4e10c47b3807d1f3607cc0a580d510662df45b981a908122ca45bd8a3b0e7e159c30341f39f8a07cc300835880fb10c47b38b7d04063c9c41983931d663a7c6c48319064e1b4c2048b2916f628ec0a5873f0362035423384f91dde16645b980470ace06a446c862d1ef2383c78180071f8a2c542678c8b078e2e846ce84f50f7a2a543e68f9b065e241418b8f93191a3e0c68b8a3901661fe45658f1f1e1a31d47638ec9035a13fc31f875d033a32bc03e44318fe203521accb73008e06a447387db06b10e4e1018409165220cc5bd8a3b0e7e06c406a846716e6011c5be8567035216241bc86a30bee221c3414203840610245bd8a21120e0e4c2048b7b16fa001c406439399ae13cc49385a308ad080e5b980390812080c4198b7d01aa052c3fb8b2916f628ec39f81b1000e2c5459d8393120e335c375893113861d020a5c439106610245948b7b14762c640d88cfd086203545b9804716fa159c0d48ae71442001c0a58c6b08ce22941d3889b18760d1c2a5898108ae257431e8a6f094e1d94287875717b910e62048b7b10662dcc15d8ae688631fc406a440981aa1fc45bc43cf801619121c9cb730abe06a442a85890d461aac157843f0ae611d423885c70b9a13121accc6104dd0d4e2c080591036152219ac78f17890ca67c58f8d11b6147c553431b8ce6120a0a5c58d02950bbe21087ec84d317e42a4422f96b602f210ac50b1b4a102c33a831b087105962f5838c81ab2dc443a8b7d01aa2dec41984f1060a206c2f680fd0b3d03565b8887516fa085406a883309e200dc0b286f519b220345928b1f16f20d4c2ae83450722024c51080090fee31ac2008abb11561bb422b88bd17b9059606a839301aa20cc1ca84f91e0608547778e0f1a02142c5b88d9d1b4a102c3698b7311b2362410d8c6917da322c18b86d91e1a3c7c1ac821d09ea1ef47e28eb302ca024c34f822f1d3e3a9c75d880d16e620cc5be8f031ed209241da833506520bbc51c8f2704d10e4e5bc880c8723018c2e4435396e2241c4e84335990217045c8801f0ba6336a117cb71120e135a0b2c0d5101a383c68080d51b3a362410d850b1b4a102c5b988d9062e059474f8ea710660e5427c8f03042a3bbc3698c6917da322c36c8f0d1e3e0d6410e84f50f7a379c7e28eb31ed20ed419a8f691c1e34045b880d51b3a362410d850b1b4a102c5b988d9062e1b4c6348bed19160d64419839509f23bbc43a84f11f8a085478180090fee1be445784311ef227cc5008f27140e08ba19ac46112ee0ca41778a391e4e09a62758f9b0aed09261f683e906da))) (q (q (ReplayFast.packedGroup 6 0xb442234485890a305a25ccb7d0916260a259c5ed05fe05fc1428c8489632de42ae876a895b340428582d31b3912866e98d8701d611d2241c2d90ad911d62938b9285c30a041704437990210da1f1c60507c51186003836287c712441f1445b990e14fa1dfc3bf0c49116619281b8836b06d456543658ba60bac43d836488af1f4447a82dc81f3165407c44539d3e19da223c2d9125110e65e28800877334045b88d170771007e180801f00422a045e6809a886b34043a68b70886310d41a885bc883b2de42e988068747374c27b88c70745105e7598c8b1742145c1448b92881719ec77b440980061512203ca8d186e282a07ccf8b01f212cc12ec28504b90f3e5108ae0877f023c4c843b992c60dca1d1cbcb0a4e2f121cacf6f03e50e4e2798e9e872313cc74f40499f26166402442039f362df41018f6d088e07cc5bd8f7906aa16643a7421783fa085a1bbceb30c6e0dca1aac1ed0fa216647bd42039eda07cc101859903da0d52101cb7b1ef60f743e88f7f034e3e5410143758cc21aa2152c71305490dbe26d8a9085873da45bc8f6d03e623d42ba81650586068a1b2c5ad18490d661f085c1158a2a0a0f4cf0903d1072e5c881cb151d0d560d38f930407080c0d143539dde09941a9432f9f263db47bf832e86a71b6427a82c686633dfc0d18f9504050cbe0f685b4858f3c0c27c82c6865705940d142c78f7a0b1a16ec1a705b90c9e0fb8548861700b45b08b7c85f72df42ab8a6885eb312c3c642f3818a128a15ac36505690b4e169839685df3e4c32c42e59796209439c41b58f062342046c1c1036901267bd8b7b1f263e547c58f8d11b63dfc28f875a805b02345be802d16f20b940168b7900921fc2172c2fb1066125c319805916f6157463585810a9d01260158a1d16fa023417289e10c0a243c488882f00910b960168b7916fa124432a8aeb00550b1e54a82c6811b00ac01682e505de2de441985d5068a119c5be81510aba0e04474808d13210bbe5bd883316fa16040168b790aba00ac0a88a190d4e20cc02c8b7c85cb00ac50c890713c1092627c87bf0f620ed41244217834e085a16ec20303450b4e48581b2816f0c4448580b683d32fa40f442c791a20922161c2fd0fa207b426d8f7885633db40f441c38382070c3a442659d661ee435b83c684931f3456581a717be085e0d18f93040715d40b241ff8f3a3e420fec3bf0f9d07ce1df8f8483db28e43e741e994723e120f0cf0f1e41075678687c083a33c3479041bb8d9e1ea20dcc6cf0f45002e00587a283631e843d141a79f8a1f520c1cfc50f2905967e2818282bb032c28a40fd976a03f20abc55d0d99054e187816482a31244431414383da2dd208ac76d16ed03c64998b7c81d7033c34840d7838e1472008c37703a90036006801081ab0cac36c40cf872e19e2040c081055502de0dc8c88815713d43df40838da20452016c02d16f901f60b5854e805b00b45bd8581005601f40168b7b07d6111a03ec83316522bac36180590bda01f40bf8a3716e6154c2a3891b0882035c03882ae80fb244c51e407799da256a024ca051396186201ec8dd115900b6235802b96fa06c40158833103500ae015802d16fa01f40e081e8805700f45bc8b7b101a2884522807d0056185c5be81c1005a0bfc0d882cf16f620cc24b803d16f22ca439f8b71019e050451084a7001201dc3af80490e2e2dec0048b79106605045b8875f165221cc05581d10a36020c34c88bd081a257a041cbdd0ea6060465a407796e22de43af88731406339432081ff166e1c12024c0a710e620cc2d484a5016e2a84411840d01e2024c5b3804d02ad00f60d88b7d007a01f412d802d092601fc0dd403d80fa2df40288eb31a02142c5b880e9036212447e2849509262ff412d802d005621cc27c88331ef22dec24b81c11e060e5422c8eef144200246ce83cf1b4a102c2f381f31d3e00f41f6873f17ea0db43fe8623101a31ac5228f2702be2c941c889f311fe22944d3828b1f36361c54287b51876086c22d862b05ca023c06a403d96e200ac5bd81b116fa1244074807d00a207cc4198395005a21cc0e0834514422dc45fe862318d629145b5888b13222294145877b055e024c61d82e50c562aea016cb7b16fa01f4302802d16f22032016c02d16fa01f40d8854300fe164451086e2805b2df403e860516f600f40158b711a02142c5be807d16f620cc30283951dde06c424b84591f363c9c7e285430a720b0c15e84f91ef20704781849500a23acc27980091b3a012474f83cf1b4a102c2f3802d0e7e0db43fe880d04462c941c889f311fe09245428d870436116c06a809f00ee208a016cb7116fa01f427981b10a860af45bd81c10a72012451088330c0a0e5401689e6807b2de4406402d868a11a43bd8623080d00ae179883316f606c424b8b7d00fa0e5401582ff005a2de459481410e7e119c467402d80fe2dcc24a82ef14421b8a015c8330362125c5bd82f308b201f45be8b7316e203a4015880d16f20144101824880572dec179802b16f22032015cb7305e620cc0d88b7b072a01f401584bb09720b541a28b7d16e6159c03e81c104ca050c0f0402b80fa2df45b982f3068a06c412d856705fe2dec4198395038200b416e80eb122615345798587059e0b4c189802b08d2188c20e402b96e601f412d8b7d0382) (ReplayFast.packedGroup 6 0x2f7408640059a02361c10d8de71ba6001200fceb3003d07767598eef1dee092402482170f1902560ef81dd04c501660448308807b0094419807116f62dd401e8b7916fa1604245855d16fa2dc45f383810a9d00f601e8b71004a21d4419807116f62ca45be8b0f0b02125c521838100b228f42a78b730ad21d7c04a883316522c3c521879b06a502563a4893f057a02520dec6c317ce0e045668b78807b00f45bd841d007a2de40388b7b16e62dd40de8b7516f600f40828b78837b284c5be81c7070206f216ec2dd0ce100f60128b7d10662dc456c87bb0fc62dd200fc03d06ed006600c801e87f3374c5ba8d010a1636741698ddb1a2e10d41b743cf96ea05fc1a543939542121204acb2911121d7c57f8095080a22f21a4cb7b16ea05fc17f8ea71d663aec1908f9b1ece2de40388f7b16e208c451e839304923bdc259834887273e2c7c688db07f22adc204402580e22dc424c802516f90d4e57f847d0129081e5ee836683e73acc62540b7816e2dd20ecc9071d3d02660668098839f0e4c190412b96ee18042e0817680e32dd45bd88af00e21bc45b8407189f23c0c7778d0116ea2dc44b180710056142c6ce82d31ba6376c68b84350256073c707836f0da60b042678c8b043a13d43de80271bce081c29382c31d661b645e2867b08ae3e6c1e741cf96fa07645ba412b89f23c0c7778d0116ea2dc44b180710056142c6ce82d31ba6376c68b843506a6383c1b786d30582133c645821d09ea1ef47cd80271ef6379c29382c3178a3aa40e784571e4e04ac0f943539e4e2df45ba81c116f6267c2c08f9b1ece34042858d9d05a61b4c038802b1ba6133c6ed802703723dec6f3872302fe0bfc29381230062185c6f782c307760fe424f829519662b1c1a943cf9e063dec5b88f27079e07ca0eccb710ba62dec24785810aba122c4bd891303b21082229cb7507aa05fc17f84b30d7104ae5b884e709e6114a082cb7d0b020704245854881fb194c082407189522df4012cb7b0bda2dd45bb82ff02fe09cc05280710b02070457d80fd0256127c56d80bd09fa0514210802516c614c41d4412396ea2dec2f6817f0966048a254c4d516e10d665ba8d9d06b112664ff84aa877f2ddc1df447594762b4a22bcf0309f2234221fcd0116e2345c4b186a8858736745ba8b7112c60b0a1b7c76311b212821acc8d90e650d3e781834e86ab0d64586433189f2330a11dca5503d5085e2df8903035a25ac3c441f396fe2b2c21f83cb06de3d9c0f9411f88fa047c5248ade80cb2c8455f806483e73db40f9821706aa16640d38f7b066105d60b0817504ba08ea206cb3f14762c9c58b44058d3202a4206840486b3310c58942dd8c02067c084404986b20d9454a8acb17be1f4402482dc853f180414f42f58b820bd221fcacb0796326410b44378d4a043a067c0cf1bdd10be18b88e2885322243af840c882b11dc62a843e87f33e2c48184d300e103464c780d106e90a961528b7087ab0bfc5fb42a58d3e0a9218acf0309f20c521dfc02b16e90eb61b28aca87470dbc7b343758f1a2eea1b2c4f90f610d6627c87be86132f0420c8aa30829069616a81a509390bde0008b9885c3287445c429180320a42163c3e50c020d62148c02105222f246234005978a0b940028374804f2dc41e780268587340468b84350e71009e01384db14422de45be848b077d07661f680890a2212fa0afc2f716ed03e617f8868804f2dc40138a2115c1013e5bb8aa111f5009e5be8b791dde143c79384db1d3e2dd4680850b1ba611641928b710926379c31885270f66009c0ec804f02c206a41b280f916f20d142e9855d02c2131c5ba81a909b60b545aa823105322fc40af83f90a1903e670784ad1916376c1e38def09ea2e4c75383211f363da47bc84f91e0623445658bdf0f7a2a545bc849116f60b1c07c85c108523acc1618456809f2de4287802703b2136c74f8d010a16374c22c83250c621ecc6f38f2716ea3da45b98d87072e36746ed821b0e463e6c27c8f031dde3a7c1e384f50f7a2a546f784911ef22dec1708eef078e13d4293849509223de45bd8dd304b6070402882951d661b542108ba111fe03e4163835318ea013c65942e19c1e11d47538321058e234407c8acb00062f7c1d184eb08ad0b0e75d8436809f18040cf878e804f2ddc5ba82ff16f2143c24a849316e23c9c26d8869009e2ddc17f81c10aba0d142e9838106d60db43bd8991134e0eb4089846d011e1ff42178433055e009c18484a90c1a0f645628498809f013c5bb82ff03822de42ae83450ba6058416a8b5511960e6417084c705322a0c0af86030bfe1484549404f9b0e3e6c7b48eef1d3e34042858dd308b20c9431887b31c22322c1e384f509f23c0c3de8a9516ee149c6f38b79092a124c248855d1ef22dec5b883971bb637bc5c98ea706420b1c46880f91596231c2e082c316fe320475d86771d6619241ea83b10c9e013a287ca2116e22b8426d8b7d14420efa286c5d30226336c13784bf012605244898400877f2de42ae83450ba631ac52283be89e3060413941d996220762275c4eb1ed907661b381d902a10cde2e982ab0ffa0cdc137429f8b820a7c54744eb845a2dfa26dc4f316e1135e41d8b0c85cb374c6f3852705c913164ac89e086eb361c6808b710b1e0dd2172c2e5178905de17f8176888f)) (q (ReplayFast.packedGroup 6 0x6ac5d485db05020604050810f19760fac252805907de02ec1bc858904a600f44098a2701e6110c30f8519022a12245ee8b03098a1d4205dcb7900962dd45d4818116fa17a463681ab0142043c02c83ef16e2156405d842105720ab4336810c81772df40258b750bd231b40d580a1004a043c5bc8eb316e213e47778d010a1600ac6e983250c620a443fc863f115e3de429381bb1bce16647b38f031e4e02ec5be8cbb094a0fac2e28aa103821bfc08388ff047a336a05dce0f19160eec132833b152a1f346ce82d311822e4c36c845715962f7c20d841d075e02e47c788d7131e3c2463188e309e63a7a02cc3eb16fa17a463681ab014200ac14080a7061a176c14887f916e61f6c02c8567017611b4623863508be16841648479043204ec580410f96e21bc2050c5e91296013c11f83f5094a16e201ec0a716fa028401e83930829041e01e81888097149c6f3802516f216647b38f031a02142c5be8b711a2e258c05b86d3099e012c5bb8e0f0cc6322c5ba802b1ba623045c9821d020e3bbc39a84f91ef20cec1618bc507fe043c1eb8c7508ae0ed43e68b7109f2383c6808963016e2ddc0158dd311822e4c0128b790b323d9c78180dd1d3e10bc784831517be106c20e83af01723e3c46b8f27131d043e293804b1c1e379c5bb8b750056374c5b88b7d020e0b0c5e28d0112c6345c05b850b0cc61b4c2678c8b11822e4c10e8f031dde13e419d87351ef200945bc85991ece1b6420584571e120c541da81ed17be106c20e83af01723e3c46b8f27131d01665be8b730352159c3ed83eb0b8a200c02c87ef18be0622083c6f116e1012e680850b16e2258c68b80b70da6133c0dd85271bce07ec6e988c119aa0eec5be8b7504fe361c21f8cb3043a3c0c0258eef09f20cec1f585c516e60bfc07c81c10bd20a447b38b79021e0de42c482530a9a3c9c0e784f30ac62a5422b8e9f1596080c4c78f09085e367422681070252231c1e2809302261c9a087cb7916fa070465d84a714420f747bc83eb1dde03e42f482910c7e0bfc29380250b323d9c36c8457076a1f340878001052a10842fc88ff188e200c522410f9d662df45b88e11178a3c9c279840b15963a7c256404b96e22df45ba827f16e6161417f81c10bd22de401289f90d42079c40f83dd1476250c508827515822af4561816b04660d1c4dc88a50b0e29fc08785230096195c24683a908ca060400a827a84ff0bfc1cc827f16b107ee5b885e916fa143c5ba802b03820bfc4a5815f196a0b641278241030205e444c80a9014a10840c481fb056e0bec1898b790ebe2dc4444802513f2079c17486a114b215641c787ab11a90c4e094831308460e32287cb7305aa2dd40158944808b2df42bd80450b4112b662584ac884f2b2c1d1cbdf08350d4e5b8865306a50e3e2ac8afe87170e8c7b4400b83c6002a113c3710015078e16986d6837f078c0df838b071e089a1a9c715084d0d26011801b061a17a40538cfa854318042e082a086873c0c27c834907ae0d4a198c78d06ca0cc20cbc197068506ee6f38527037508566f382148a1b2ddc06582c482bb0d5c1a8815d055513f66808d9d05a62dc40758c5d052d0d26759834906a613d635b88e289df3acc4ec84a889b3136407744eb8e4a238a273cd870ce1136e6f383fd05ba12a220ac3eb0bd2105212cc36106760c8478a8f1708aa096418b442f9002137a1b7c42f18c50bd617a8b5106dd134e784840b9d66102a202c4051f1d00965bd80250e6a2df2256c3751932106c1bb81a301723e3c46b85f51ecd12ae300819f18f912a61fe86b70581126613386b704ed123e27c82f4886f02dc2f242e9886e2dc205dc46505d202ea169c50b05a62dd21e0cb750cba0f020c1cf9503050bf67ca82fc890b3e5463d447d9f2a1962230cf93030510767c982fc88373e4c63d44099ede3dfa202cf6d0fad0ffe75486e0834f3e6c0d343779f361e420eacccf03a90dbe38381d486c313d40ea4353999e1ef21a4c7070f790c2666787be85eb1c1c3df42c188361c2213bc41b1df1099e6408ef884c70bac16b874884930d841bb41df83be0dba116c46116f9085e39c8b7483f720dc45e40978042025a0efc0b709dd03ae05b8d9d0cea13bc0758b7483bb0eec132411199160b0413240eb994e242c07540a1839225fc55083fe80e32c6c59c8b18809328645ee89e0807b0fcc050402580e200f4013802516e2149c0888a4d143a2bdc7778d010a16374c192863108b23a7c3d989631a2e02dc6ed8723078e13d46f382c31bde32cc1908ea703be0d5459c8b3d16f617b45ba817f1b3a279c4f98a0115d6244c7938f7b16fa3e6c3dd8581144607ec0388025007a009c7938b710222293450e8af71dde34042858dd3064a18c422c8e9f0f66258c68b80b71bb61c8c1e384f516ea379c6f78527058632cc0ef835516fa3e6c5bd85ed1b3a10d40bf8a4515d6244c7bd88d90d62159c7b3804916ea244c4a88b81190e16ac13b8b850be101260248e0f15f619cc1a440499d663a9c77783210c9208b477b81dd05ea01220fdcb731b0e21ec54285470c9a0c6c139891b045a1c5c054858b1dee1ba438682490d921b1c7b3862f04ce122c30741df907220ec4ea4111804a2dc45bd8b7d16ea05fc1868581022201c4012883910762752088c5ed103a09cc08881fa821b) (ReplayFast.packedGroup 6 0x18c42938de705a600ac6e988c119aa077427c833b152a1f3450b815501f23acc0dd85ff024a03c20ddcb75013e285c08a8617115e3de4012859916fa05847938eef1e0634046ce800b03c618c42938de705a600ac6e988c119aa077427c833b152a1f340aa8eb317320b4416c8a8f01e105863788b70822b2dd404f811516fa223c2ae8d011b3a002c0f186311c22322c0ee8f27004a00f451d88af1ef2285c0aa852701f2379c16981c11d663c0c5b884f314423a7c5d0816116e227e44f341619dde13e4327833b084206ec2ff812518ea115c56583cb02e2263c7848c6311c62e4c4608dd3165202646c3821b062e36bc6d888c7045608945c3845f0c5202cc58b409996fa193c210855d03820b5404c81610daa0a6419b41bb96fa080c027411596ea03e404f8b7d02aa285c08a85ff037604944578f79004a16647938f671dde3c0c6808d9d0016078c3188e111916077427c833b152a1f3475980f0824b18fc5478125097906ee5b889f906d904567b38d011b3a002c0f186311c22322c0ee8b7d013e2dd479380250b3222bc7bc8a1702aa07047598f03122e057c16c8a8f022a2dc44fc836c822b3bbc27c833b152a1f34078cf27004a166401e8b7109e63a7c0d38ba1034631d40fd409f8a4e34046ce81e30c62379c00582d316ea00f47818b7d16e2345c21a8963086e33540ee809f16f23da401381bf00563de470884d5022a3c9c74f8eef04b22a540a7409f9a02367400581e30c62149c5b8896316ea345c6f38435086e33540ee80f91d6600f47818b7d09f2027c0158dd3058632cc65f834301ce3bbc36c845701e2174c0df8f7903760acc26a8f2704e23a7c565863f11c60f2c6318f09131e05c20ddcb7d01e206fc7bc8b75111e149c6808b7112c6345c6f38d9d086a10dc04f802b1ba60b0c65981e30c62335401e80e71dde1b6422b800b03ba3acc65f83430c2e0a5427c80f903823c0c56884bb1e4e13cc12e8acb1d3e18fc1e58c6502e103c62938d0116e2258c5ba8d171bce367421a8437013e00ac6e982c31966078c3188cd5007a039c77786d908ae002c0ee8eb3197e0d0c27c80250b323c0c5be8f67076a03c430185ff09aa3c9c74f8acb11c60a4a078cd011b3a002c0f186310a4e2dc44b18b751a2e379c21a843719aa0774759809f0056374c1618cb3197e0d0c01e80e71dde1b6422b83b50c2e13e4012859901f23c0c5be8b9905b23c9c2798acb1d3e07b447181ba81cf009451d8b71164e20f4073409f89f2009401e8a3b14422dc46808d9d0016078c318852712c62dd468b8de7086a10dc66a81dd05fe03e47598f0316fa38445c98cbf06860ab404f86030bfe13547938a8d1d3e3bbc47186d908ae2b2c1e581bf1ef205c44c78f0918c60f841f286010b8213fc61588bb153a1e4a04fcb75055a060c6808d9d0016078c318852716e2258c68b8de7086a10dc66a81dd1d6638445c98cbf068613e401e8f0316fa09fc6c3827916fa2dd413f8d87055a120c0e0815f05fe060c2ae8d011b3a002c0f186310a4e2dc44b18d171bce10d421b8cd503ba3acc7088b93197e0d0c27c803d1e0627e413a86a10a0a03c42c38f791972072c79384f312223a7c47184db08ae2b2c1e581e7131e3c24133801f1896374c3388219013e0f1213cceef0db2115c79384f315963a7c08283cb11c63de40f3898f1e12318c16e840a837f2dd40e085810296114a0c1c5d316fa223c2ae80f903822dc45b987db13320b540b0846d0306101c0df89bd011209e2156cd011b3a002c0f186310a4e2dc44b18b751a2e379c21a843719aa07747598e11172632fc1a184f9004a166401e8f0316fa3d9c1568eef0db2115c1da82b70c0617fc26a8f271d3e2b2c4718292856f34046ce800b03c618c42938b7112c62dd468b8de7086a10dc66a81dd1d6638445c98cbf06863d9c1568eef0db2115c1da84f9004a166407c803d1e062df44a582d91e4e13cc5658e9f03da238c0ddc1a70526068c2f58165052206ea156ca210559039e0738a64855b2dc44fc89e685270bfc0f681a70346059420d8bdf05623de44c78bf71e120a0414f8c6284f31b5419b423f880e2dc210cc025165228ec5b886a5107a0862065c2c50c860b2c06580cd04a21b54264421995fe10a410c8b148467101c5b842198be609e20b5c03d004a231c42388dd168a13fc27b8c750f9a115c0d38acb02d6068a0ffc1fd03d3106c230832a837718fc20d8c6303d1053e7b48b791d6613e4777803d1e06105c22b8acb17be05c43e8898f034e3c240d1814f03fd060e1f483ed0aaa1ff20a7c0251f163e342958aa9155614a427f8293029d043620487d1030604340d1417199321f440d381bb034505765ba82ff02e22df45c0846d0b1206a40538bf9013211dc3fe815d0879080e5be80170cbd07fe20d816483f7059422b842683cf32643e881a7075e06ee0b281ab883612141c588d682d70e8c0b2413b9e12263c0874115965a00945b88a6519b224444878afe821f32645bc8f670b320cba086c16508fa02867c7838b03fd00f65be8007007901161f58b7d09221fac2f085bb0aba170c5bb81c10142057c0228550807b2df401e8491197502ee089836c8143119416c830280b32df42b381a91149012e5be8563177a187a01ecb7916fa2dc42f4804b014e2dd4457830d18da)))) (q (q (q (ReplayFast.packedGroup 6 0x34042858b71007a002c1df8dd3064a18c422c8e0f19160eec2938de71b120e5c4608b93043a3c0c01a8eef09f20cec5b9802716fa00941ac8bc507fe145c4688acb079600fc1b6812d13fe11a46368e9f0ffa10bc292813a807f3c9c1868eef16e62df40d487db0ace009401e800b077e009c51d859900a2169413786011006119422f87e503ca0e741d08eb30816312c1a78375007d01462368f2709f23bbc01e8f03144e102c784898f02e1012e680850b16e200f400583bf1ba60c9431884591c1e322c1dd85271bce36241cb88c11726087478180351dde13e419d8b7316ea23645be87db004a009c2cc8d170762258c32483ff0a2e234479384f315963a7c1e5842f1e12263c01f834f192500fe0fe839508c204340d18f7902ca05d41778f67080900d63788b70805723241b9400b96fa002c0158051006a2dd4183800b00ba11dc5be81c100560cf41a2855d06f22dc40c1888f02aa029c50b8aa109aa128c25b8119088e1c6c673403596e200f45ba800b005600fc01384f305fe28845be81c1068a15741bc8a451306321c3bd8497006900fe012803d147634042858d1716e2258c05b86d3001628840158b7516fa07042e9834509f238442ae8f031bce18c4331852705fe322c6ce8057086a3de421b8b93043a13547938a8d1d3e3bbc4c1832104b212d422b80ef15960f2c0b8898f1e1210bc1728035118e2e04273403591762da2015c04b16ea00ac04f8307001601745be85890382193c1308477004a2de451d837916e203e445780a702aa285c08c809b10f60d2c1ce8181020200fc218846d0be6144c54f80ef055e00d416f812712c2187c329882b0a9a18bc159866f10ba169a04dc09f00162dcc0ae403588ee00d43f78921013a02c43fe82f880972df404f8f270c9e002c27c8e1108ee00945bc85991ece00f47818d010a162dc46f38527014e0c043db8a171ef22dd40e0858902aa03c402585ff009e3bbc6ce834b17f20e740ae844d05a6078c0c084f31b0e133c3318e9f0436322c1e38259152a1f340d381a302ca106c5ef8acb11a2073c18b8b931b62231c5a2822b118208942188b871ba617cc22f88890282258410488430e262a843fd8cf6809f27e41b6404b96fa027c5ba815501f2002c02e85890382285c180847706f2252c0af8447079a0d441ab804f02f2084404d82fb0a9a00fc02540f1813e002c5b9815c813f2de4012809f001600f45ba80f1144213e47778d010a162dc44b18d17016e1b4c0158dd3099e2df42c481c10c3a16647b38f031bce149c17f88c119aa0eec09286030bfe13547938e9f058611341e38cb30676073c54a8457159607b40d381a302ca106c5ef8f7907aa114c57d891b02fe17b418d829d01de0f240c28389070a30aa092cd010a162dc44b18d17016e1b4c5ba809f0056374c267861d0a4e379c4608cd50776002c130803d16f203c414a82ff004a13e477785991ece2df41bc8f0311663c9c27982c31d3e32cc1e383210676115c54a8acb03da069c0d1816508362f7c7bc81158bb22b6a078c6f116e1027e7088b7d16ea0704680850b16e2258c68b80b70da600945bc85991ece002c01e8f031bce18c4331852705fe322c27c8a211b3a10d421b8b93043a027c0788eef0676045430185ff09aa3c9c0e78e9f152a115c56581ed0526069c40081a3000a059420d8bdf1ef2267c2ec8bf70b3e090412380a50f9602f4410411589f23c0c7088d0116e2258c68b80b70a16198c36986311916149c5ba8de71b3a10d421b8b93043a00f40058a21022a03c4777833b013e361c17f80f916fa16240e0802516f228ec2cc8f67129626740af876f0b0a0b644048f2709e6073c54a8e9f08ae2b2c14988010ce2001446e8b450ebe2964135806d0c561a7c454834707a503c60788b70813f38446808b7112c6345c05b850b0cc61b4c3188c8b0a4e2dd46f38d9d086a10dc5c9821d022a002c27c82ff16fa07040128b790b323d9c1bc803d1e06027c79384f31dde073c19d8457152a2b2c0f681a70346059420d8bdf1ef2050c48d83bd03b5045600584f91c2234042858b7112c6345c05b86d30c62322c5ba866316fa16240128b790b323d9c1bc803d1e062dcc6c487db11b2027c1d883171e4e3bbc10e81cf0676115c54a8acb03da24840d381a302ca106c5ef8f7909b205da078c9f913cd027e2038b708133318c300819f05420cd202bcb750b0212cc018848b0296182426882ae8017027c5ba8057004e00ac7938f6909f23c0c6808d9d0016078c3188e11191607745bc8183047e3bbc19d8a9501f202646c3821b115e3de46f382d31d662dc42798e9f1742053c0b58c5681332df444782330131015e5ba809f115e3de450b8b7d02aa149c07c8d011b3a078c3188de700160b4c7598f0316e204540158dd3118233540ee81611dde13e4327833b01e20d142e9855d111e096c163809908422dcc6c3887b0436015c2ff82b304e23c9c27c803d1e062dc42798e9f174231d422b8acb079605c44c78f0918c6238c6598bcb1b5e36c411583c5119208945c3871307b2339a02bcb7d0c9e223c210855d0ba60d1405382ff03822dc42418b990a0a080c3c582d10b42015c239845f144204644c889a302de024c20040f196ea027c4578f79004a16645be811502c23c9c7b38eef1e0634046ce800b03c6) (ReplayFast.packedGroup 6 0x2e605c81a2825b27ec1b6412b93b20f5c63141279dde318c19841258e3e0ad208ccf0311a2074422a84511e1223241b7410f96f615fc4cf807f0fb20aaa006c00d16e904364838c7082030fdc2ee40f188421b12077c0ef035a036a073c801085e123c07340ef85ea3c0c06d809f0b8206d2073c3ad013d03761fe828f0581036e78183fd03aa027c22b8aca819f3c0c27c86388163318c255842e80af173c5ec8056813f2a5400d409d8f621afc0f0409597b2113a006c00d16f62df41ad82ff038200b404a849f0bf61dc204ac00d16fa2dec2c085ed02fe13ec0e08452811f19d404a4065890e2df2008cd171b0e32342c78094801b2df4016809d001a2d1c2ff86030ace011c16d846705fe0704497810b02f220440db8015109a076c29e85430e86075c106400d81622de404784f91e0616641858a3b1ece3c9c04e862d1d3e0bfc0328d170cba2df40168e111b0e0c4436984cf19160f1c0068eb3013e2e84777833b152a004403f82ff16fa07040168f79133e1dc406483d515b6091c410401180362b2c22b82d701f231d44a583e107ca18042e081ad025613fc30185ff185622ec0ce87fe801b0c2c0588b791476003404f8eee801b02740588b7906162ca451d808f00fe003406e8f7916fa0de474f862d005a38440328d170cba361c18886d3099e322c1e38b730ebe13e478185991ece3c9c2338de705fe070419d8a9500362b2c22b8321013e039c16b80910ee203e44a580cf0a62055c00883471042095c4c840cf990e04bc0678d0301ca036c25e85f681cf00b4708886681bb2df41bc85890bda0d7456d850712f62a7c45340bb90020b02058c30b0162264c52585cf106e338a058c30b054e243c4888c4f1325027e2408c7f19c502765be81c1013a2de451d80b105b6027c66b40b1813a28844838b7914762dcc1bd893113c9027e5bc8b2912621fa41bd8b9e813b241c4c98c7081370a6c14f40959a2e2f2c3238216811f0c2c594874a80cb2df4016853680bb2ca423a4057906e3372025c48f009501465be802502fe13a4117404b952a318c1d6801a807f002c0128bd91652295c23a883501fd00f61078b7c806b2cb43a5402b892e25ea00dcbdf03da07a2005c00b16ee2dc401a86f5004a0efc0138a3b0036088c41d80a280372dc42798f2716ea006c18680a704e605cc636802b09f23c0c7778d010a162dc401e800b077e374c192863108b2383c64583bb0a4e379c01f8d87072e23045c9821d067622bc7bc8027004a16645be8e9f0642234456583cb02e21f344c781a71e12068c217816508362f7c7b385d3009611b405d83ed06da10842348a7b0516023c1fd863f1d66306a025ce0f1a02231c3248d9d043500fe5ba801b115e002c5bb8b71006a1bd443d8025077e009c51d803f0be6088c41d8bdd00a200ac27c8f031dde3404285803d00160efc6e983250c6211647078c8b0776149c6f38027006a2dd400d88af1b3a0b4c4608b93043a0cec793830d004a21a45be81a91ef2166474f832111a22b2c1e581710f9a263c0d38f090346059420d8bdf1ece174c136863f18c6238c759837900960e72028ca1f09da11740328a0f0ca2166c4a9404b87f6076a01fcf2716ea006c18680a704e605cc01584f91dde22bc7bc803d00162dc41df8d010a16374c192863108b2383c64583bb0a4e379c7818b7d052218fc6ce82d311822e4c10e833b007e2e0475986d911a22b2c1e58171131e3c24631839111c500fe79384f91e0600fc75986d911a22b2c1e58171131e3c2463188e31d3e27fc1b6403f814e11dc218402b8de22dc200dcb75007a002c5bb8b71006a0efc01380251a02142c6e983250c6211647078c8b0776149c6f38f0316fa258c51080e701ba3bbc1fc82c31d3e13e410e8bc506420cec21788d11e120c541e5801b09f20a442f68f7902e23c9c4c7401b8056361c2b3803f0036008c43480951516151c3cd84cd113a31ac52283a4807f00f400583bf004e2dd40128a3b007e09b414885d70be62c5a01fcb7516fa06a401e800b16ee2dc41df802701ce13e47818eef1c1e258c1fc8d010a16374c19286311916037474f832111a211641dd821d0676149c6f382c3178a10bc18a83cb1e1200942cc863f1e4e263c0fe8171034e3de40d1816508360ac41ca8f67069e12e40f9402b807a002c5bb8b71077e009c07384f91e063bbc707896307f234042858dd3064a18c464580dd1d3e0c8446884590776087419d85271bce0b0c5e2842f062a0f2c7848d9d1a2e2dd4012859916fa3c9c4c781fd02e2069c7bc81a302ca106c15883951ece0d3c0a5802a806b34042858b71007a002c1df8dd3064a18c422c8e0f19160eec2938de716ee3c0c5be802516e636241cb88c1172608745ba80351dde13e419d804b115e3de4793803f107220ec1ac8bc507fe145c4688acb079601441f483ed06da1af42348e9f085e3c244c7810f0a4a24e2028c03509f23c0c0058e0f1a02142c01e83bf1ba60c943188c8b0a4e379c6c4839711822e4c7778b7306b22f141ff851711a211641dd821d06763c9c56583cb16fa2dd43ed804b061a21a423688af1ef206a4012805100ae002c01f8b77107620e45ee8469097d015e40189ed055e09bc1a284bd024e174408787e5131e0e74269403f80962dd418688691e4e2dd402588af1ef2)) (q (ReplayFast.packedGroup 6 0x25c4182844b013e09ec11e8128816328844f340af96e22884546409f838212744a5408f9a2e023a04ec29700bd01f65b88665001501de41d8b0c80db0de42b3845a801f149c6f38dd30cba0c9431880cc8003000400786030bfe07245ba82ff08ce2dd40bc8a21012201b44f0891310220a1400a80770a6214e409086b880ef1d0c1228991067e16ac35c80430a5e1a2a036ca210dc5005e05d80e6802731d43858bef09e900060e482d7002628840008b4716e9004e4308b74801f2c9c15f800f013a2f7441d8cd901e1003e00780170026125c51d810e80270724006801706f214dc0778b2701220b5c5a7800f00260afc58b8b0f00da28845938ce316760a9c1b681f912a226c44fb89ef0e1a05b44ef406d96f62b6c2bf898900fa058c53c836c802f005c708800d1ba614dc68b865d064a18c464581c9016a3a7c7598ba1076e0f1c0778a21164e0b5c048860b0a4e379c5a789e106da244c4d889df00da2c9c58b8a7314422b846818f271ece16641c3874b153a1c8427f80b701ad01b65bd8989015e16045ba40179c2200342938dd31bce14dc68b8a3b16f606bc6c3831111822e4c15f8f7b092e19741928631191602d474f8eb317420edc1e38a2105ae02443058611169e3d9c00b8ae119c627841b68d03122626ac4db80771e2e28845708d03062223045c988e314763dec5bd84971e4e140c46d832909fe1aa41fe8309178a2a54625827700da0d9435988b715962bf40b8872b01a203cc1e188191b3501de03b8bc516ea1aa42c080b11a5634a409c897b0c0603ea03bceb311c63c9c2778077091e1acc45b809f15fa2b2c3958365127a09dc7648c4a81f704dc30f40f5899e0442078c68d16f61bc451085ed01e216045ba40f196f605f40e489890026003c56d801705ae152435384fb0bfe180c15e855710fa090c09980f4815f058c057807d0bdd03be5b98567036d00b6016801a81d3174c07d823481af13ac06d40cd8622084a065c2ff024502e6233833f1006014c39f40b5920e31c2058c02516fa07045bd868515d902861448b92813b28844f04077895203ba036c499013a2b2c1e580cf02e1017e2938cd4808b2dcc0d4804480bb1264067403f872e230462b8dd3007e086a02bc7290b622eb405a8aad0e4101165b982e7008e159c0db89a501e2079201fc02d1b35009e00d8026807b102424280a1017100b6006802d16ed00de00d8027001600945ec8b06806b03f45b8402b801628a4070401b96fa006c2b3800b143200945b8802b00ae2b7c5ec83810cca125c5248a3b148a2bfc5bc8525068a175459587fd1a1900ae015800716f900ae00d8b7d16ea00fc00d8b7d16ea06a42b3802b05aa00f44a5402b805600940058bd9071e2ddc01b846b006a2de201fc0cd16ee0b544a5403d803606940054037806e2dda01ac00b143200944758b7d0922195403b401b8162006c0058a1916fa0094302805715be125c51d899b16f2291412b8255068a264200dc00b004a00f402b8eef016200d42e9834516fa157401e805f1c222dd40e08d9d16e2252c17f888f16c60934127801b16fa1574012800b17b22cfc50c88eb00ba2bfc41b890f06fe00fc3f989bf03d601ac210401b9ed2032c26384f31e4e3a7c5b889631a2e04147bc8d011b0e142c1cb86d303722dcc0158eb3004a379c2f38c8b03ba085465f86d911c601b42478365152a2b2c00d81e71f1a0dd45548aab0a5214ac08484ff0e6d00d6012800b007a2f6402f8b7514322df45bc805d006a2bfc487889d12961fcc1278251132100f602f8b7d01622dd40e0800b14322dc406b804513f20aa401e4045808a2dd206bc0b116ea002c50c80d716e227e415486a516e622240e980e916e227e435040e996e62de45be800b0efe070401288eb103e2cfc51d8b4b03d5035e5ba805f16fa252c1278241001617a4094842d1131017e5be80b116ea0704005802516e2017c06b860505661bc456f891908d6125c66c8c5b16f2266c2eb834504aa264206bcb75019a2df40588b75038200ac0058a19004a23ac5b880d70922157432a8ced12b6023407440d7801600942358b7881632dcc5b8800b004a047c058800716f902c65ba8b77019a2dd40588b7716f2002c2358024819b002c5be802516e211ac41981bc806f2df45b880370ae203a2058c00b14322312036c02b1d66238c6c38b7318c602c4300819f0212314a015c02b16ea0aec5be8b750b1200ac0aa8b770c0a07041bc806d060e23ec28680cd0bf222d2036cb7d16ea1624015815516ee18140e083e316f22dcc4ce875f16e222241bc800b143a055c16f869f05c20a9438988a901c20c143fd84690ce60eac10284dd04520fec06b8a09068e01b20abc00b16fa2dd4015815516ee0f8c5bc802502ae212442189c882af2dd40158b7d02aa2ddc302858903820f8c5bc8b73133a1d7c5b88889004a0d4c52c415580562df4003802b197600ac5be800b004a12442358b7881fb066c07e40e180162dc40ce8196805700940058b3f16fa2dc401588330f7603845bc8b750d86260a015cb7500162ddc5be8379004a1624015800b004a2de4594874a805715740158ade829f2b2c067813a829700345bb802d16e9050664c88d703fa050209dcc990275050e50c89ea81730ddc05c413b8836235c1bb813a8283106c17e813b9f1e) (ReplayFast.packedGroup 6 0x1a45ba858900b6082c003846f012217144de8253043d01ae5ba8bf90186130a026c37900f602442e28bc105020b9c5c0837d0c36001c1768b7503520134526824b065a02d2034cb7500522ddc06f8b73170233f403d802916ee037c5b982e70a6a0de40038cc90646056c2d48075025a3012026c46705ce0132033cb790922001c65d402980de009c014808b0bd202045bd806f004e28ec0058b3f000e01ac034806716ea070417f8079081e0da403985a9015e26f466d844b000623ac2898971103d022e0378027052a00a2037c0070166129425385fb011625fc03788928167001c65d408b818e0402040c00709360d7a03dc14b003501be17f8b7480bf0fd45df403d99321f4401e404f8b560b9c18f8074809b09b40b44035907a2f6459840338c06054c5178034800b2dd40028b7c805703a40198418803f17141f58418800b007c02780050122231c423846d0252264c5bc846704be0b5c6d78001010217ec01d864b01ee07d40f7807b00de09f200fc04f000a0244463884708da04a44c98b7908ce097c6d88daf044a08ac4648b67067e26442e585d1003e180c5c383d90002119c3fe85fb07ce00ec2798994803f0b5c0e080010bf62182002c00b143a279c0278a45000a01345b88a0113e6009c005802511b22dcc6d88daf0e962c6c2eb858b15aa00aa002c00b143a279c01388c7108e0094027808b004e009451d85d7118e211c0058561143a2dc43718e9f005a374c6ce83711a02133c11387b311b2361c10d8b731a2e13f402f83c7009e3bbc2938de7058632cc36d8013015600944f38a0113e627844b180611e4e009c2818db11b5e2cfc58d858b0012384400f8005085e1ec456583cb00ca2be4604811281171d2c2e282388057002c01288eb004e28ec59f8847118e044c21988b0803f231c423800b005a149c6ce8d0105a6374c6f388c117263a7c77788d91b0e2dcc68b8005085e0dd400f811312a210cc0158291078901960e0817103fe3de4158858100ca3d9a030c00b122628644f0404f809e2dc44fc836c809f013c4da836c809f36bc46c8b73009e03240868e9f076e00b46c38d9d0166345c6e98371099e36c40308847154e28845708d0301d6017c1e3808b00420f142938de70d5232cc1b689e1025a1b6c4f789f7019a037c70884390179022e46388c9005a022c16b817705222fac3b48b7a816714dc06280d10c0617fc6d788d916e6013c06482d71b6220b411588270de202cc06580e10042125c0718b2701762de45a089e10aba0d0448980d681c32a2446440b381c2032c5868b2307be0bc405940d798b61892068ca2100690326064849116f20fdc01440c9819218140e0868d0876224c48981f70a01013e02786051b5e0344635836281a32de406480290d1a1df2064c6050382293c0d081f70192031c134404f809e28844da89e6809f2884027802d05ae23645b98d9d1ba60dc41138d87108e231c6f386310a4e01d401083c515c6032c68b8ae10782003c68186e313ce278446083bb0d523a7c23489ef13ee32cc1e386db019a037c7088bc5100202f2066c02d11b2361c0658d17001e1b6c6ce8dd306e218c411383bb078e3acc48888e3017a038466c86970206035a065c1c101a203845898cd90be62dec0538804817736bc6d888d916e620b44138b23163a164a027c04f11b22dcc2c480df0382032c0e0858911b22dcc06f8379017603345bc8bc7005a0b5c0e084c10f96247c44780c911920e7c2fd40cb96f60bfc26081150195013e0718eb3005a36746e983711c22133c0888e11005a374c6ce83710382034468b84cf191628844f089071d3e2e8448988d91b0e32346d88daf00c2211c55385d7009e119c1b68d0313de27dc0ef88e3017a181466680ba81c70b5c0e08daf01c618142d480e681c7175c46382ff01de03845898cd907b617cc45d849701c628aa077c5d701ae336441c883b0145039e3468327059d038e09f8ce881c320e441d80a281af2de45bd848b0b02070406540bd920e244c0e08f271b5e36c446c8b73105a209c05e80d70b02161c0fb81f116f6293c27185ff0c4e20442d98b7881af211c6d88daf00c213fc48981c111b22dcc416882712f62d945bc8f670a06035c51880ca81af035c06d40bd85ae070424b8b1709c62dec17f84c1017a1f2a06bcf7b09c6189a068c2d705e503366d78db111b22dcc41688270c4e2cdc59d8a210cf902ee30285a90a0102d623883b281630d9c00540a18be60a42040c5fb0ffa0202046c02d1ba6345c1e088c10141012e1fe8b7b1ef2166402540738b061522014c02900e62dd40058b7d16e21bc41b5804d860e18141f5880319560134083407380e6003416b8c19012217140148b7d08ce00ec02185f907a216ac1f88339032204f420f4073801a024401480c505ae038c2e2846701ee0474208833f176100a60148a2116fa18145ba803585ae0bdc5a3402996fa181465d8b7d0c0a2dd45b8800b0ab228842d485b70b5e17e405780290332000c333871505fe1c342ce80a904fe027c4328b7305d608f401a846900e500a630281c116e2002c04680af0b5e009459f88eb147602d4510802901c225344f04029804a2b3c56a80b100162cfc5ec88eb16e2288440f85e305fe160c50089f3111a0d3401482c513ae1c5c08b40b58ea21d840c0881f05c2))) (q (q (ReplayFast.packedGroup 6 0x3a7c488803f0de22dc41db836d13de27dc0398dd31a2e1974192890f16fa3c9c7598037005200242668b27163a26cc3578e0f1bce18c44418a5b0e1e3da462088b719160c1450380a90f722dd46ce859f011a3de402d403f8876243c4888007089e0e0c4da836c80232df40088b6116e900465be853714422b845c78b770876340c6f38d17000a384403985271ba600445c9806f007e2dd405b8d8705fe21a403c401196ee16645188b7d0a6e2884570810d1d3e10ec4898b8f1d6638440398dd31a2e1974192863119162e840dc81dd1a06379c31385f31e060014793852711c62dd414882ff10d218fc1fe81d508ae2b2c31080651b3a01745e28649002219d403ccc13025d017675988e300b901d63788d031b0e0e5c70780731ba601ba02fcf6715960ed47bc8b7b16f23d9c2cc805e80b73c0c36c845706c2016a039c02d16e901c677784f9015501be6f3888080d72304035406d859a2dda035cb931966383c0028bca80d3118c652405d98960172033c18f03260654335405b952a016a02fc7cd00bd016e3e6805a80bf0e8c01c401387fa004c4718eef01be3aca02dc427007300e400381a680b30034036405180a22dd202bca4b1611013e0068780809b04ac2054049801a08c2022cdd3013900e601c81a2801b003400d403d8036374c680850b064900ee0128599004d00e60038164806f20ec66c403596fa00a60038029001a00dc2a0803504b60b5c44b855d025a1f143788a231222133457385d3030e03b4021803b0ade0d0434786250292125c36a84c704460ae4052816310be338c5ba81310ef213c201bc00716f22b9c41c883b19c500d6489843a8053002c2068026800f001c5be401f815a1852003c08116f6019c51d802916ee001c2ac8b75009201340148b77007200dc024807b1ba636741138e0f06e2345c2678c8b03ba02045bd800916ea1564759806714763de401e8b3f11d600d41b3873d00e20db448985d716420244234822d1ece013c4418895003e310402f8b77006a3bbc7078dd306e2133c6458a4d1d3e2e8463a8de70a4e3c9c51d8599014615ac42f81350afa340c2ad8aa700ae12840558d8711c62a544568c63024e0dd40a0403d8bd23c0c0148b77007200dc024807b1ba636741138e0f06e2345c1e084cf191607740408b7b001228845ba8eb30a4e3c9c0338a3b0b323de41b687c50dc611a44898e9f045a2e847b3803d0572379c14888c1008a220c2a3859d0c7e01647b38eb31c1e0dc42678c8b1d3e2e84781822703ba2ddc0048a3b0b320a3404688e310de0ff40ea8a950f9a016c59389ef09ca26c44ef40599726296c3a488e307fa075454a87cd00b62c9c4fb89ef0d2e139408b89df157a26bc4a187310e1e199c4be88290f4a1bb4343403d80522ddc01b8039014602045bd87c512262dd451086e3045a3d9c7598e0f00f6374c6ce83711a2e0f042678c8b1d3e2e841b684690bd23c0c024822703ba15642938f2700ce28ec7bc8de7052223045c988e300b2029402286f50afa217c43785470eaa04d41f78d030b3a2a9c0478675178a01a427f84ef18962c9c35781d509320d3c08c8a95062a033c01e406980522ddc0408b7b0f8a244c5ba8a21045a0db423480490012019c51d800716322cdc538873113be15a455e8347101619f42db885a80b317a4148846f122611a444c828300b20c3c2a3801516e601145ed87db0fba02141fb824519b5016613981810a122dcc3ed82e70352304c2b38856809b2dc400586f107022cfc475836b009a22dc049801e809b028c2b58b73009a016448a823706d1007e359872b0896007a027c07b16e61f6c609804e80bf0e6c4d08a0d16e5016e777845718c6053a024c83b1072028a01bc02916ee00dc41d88391442100a01bc03701822dd400380c3031100de0408b7b0016029c0148b7706da156401b85d7167e2dc43788b75061a019c2f4834907d6044c00187db0ad601243ff827280af0bac1b38a190e7a0db437189130bae024423486dd0c3609b4450404d96e62dd403d800716e2002c058807d0de20e043ed85670c7a32b41b585b7028d012641d86928073001c0148b77009a2dd40e6858906f2002c2f48039088a10b421584250892338414188988073001c65d84a516ea1624026808116f6019c51d8029025202240e2818900b600e40058b7116ee1bd402b883b0091015e005888305460da44a780b0807300e45b9404d800e01a402b8cbb094a00a4026808116f62dd42578f6704a6361c0488eef0b1236740338e0f1ef2017c03d8dd306e218c464582270776379c1f585e90d4613e478185271e4e1664060817b014a345c4608899118632345c98283088a087431f88c90676192454a83ff0f9a31d422b8acb0f8a3c9c2cc813b019e0764217405f838a062402d820b08ce007c237821e80af01346c38b7300d23bbc03d8dd31b3a0dc45ba852700523c9c0408b7b00ce16647078f79149a3a7c6f3863108ce0edc645805f078e01ac68b83c1191a23045c986db064201bc15c83f30442021c19f8f6700e616bc04b88c90c92200426f848f06ca2a5456587cd00ea2ddc6f38a4d1d3e2bac7078b7b0012288c4a780a30e7a059c37a8b211636015c5cd407586ea04ea039c007197501be034846700be2dd400381c503120de45ba8589000e01bc2db850080df) (ReplayFast.packedGroup 6 0x2df44898b7705ae2d944bd8495092617ec3e58b74800f00945bc400396ea000c41c883b1442100a001c009000e000c0bf801d04f616ac0058b7d0fb6000c0bf846701221604014400980162df43bc8817038e0bac6118b730ace011c51084670012008463586e3110d00260058779102e2df46118b730ace071c02381e500821fbc0508096800f17b4001c0190a8e21a4005801d16f6001c049800f16fa162400c85470006288437140039d3e28840338f270012007c00d83790116119c0168eef1476009c15783fb0006010c4b4820100aa0e9c1a38d870ad22f0c009800b001e00642a38b7d0b12119c04881810051004e6ce86e50026217c4f082b900ee253c4a88949010e0aac59b89791936138459080c30d5a2a5c092870c8027002c6e98319064a23240d984cf055e010c1db84f908ce024478182630026345c6468045078e0cec02f845700d60c8200fc00b16f6001c00780190a8e2df41bc84671476007419c8053010222ec4b48a21120e278200dc00b16f6001c045846701221124050802a8033002c5bd800716fa022c2338091003a2dcc5ed87db02b60abc23680a10055003e5bd80071476003c407401380161ad430980c50911003e0058b7b000e024c51d8223012e022c233802d0122264419c801316fa3c9c75984f91e063bbc013801d0a4e28843718e9f076e00bc2e080430f720cec02f845718ea2e840078d17018631b400d400f8016379c0488dd30cba003c1928d870c620b9c2bc8cd5003e0c74460401396f6001c049808b1dde009c0098d17005a374c32e832503623c9c75984f91e0618c407c8e0f1b3a322c1e083bb04ca01bc19d80d508ae017a009c30d014e11ea003c00b16f600740168b790ba6008c0438007030e002c0168dd316f21fc45be80df0de2340c285832516f600fc7938f031d6600d47078f691ef200ec2e0803700ea28845a084cf01ea3a7c64588e3174200640098a9508ae2b2c5ef805d0fa200e420d8f8b1f1a2aac2cb898f1e12318c357836c8077002c2d580bf055d001e0058b790fe22df401180df000d008e005899316f100760058b7d003a2df42c0817f0076012400585ed08ce00f200ecb7b00c601245bc855d111e0d04025800b003a01245bc87f100c6021c2eb802316fa037c01f809108da030c3fe8c4c809701e44b38151029a132a024c00b011628ec05c403d801613ec0a28497011e01f42eb80910826053409e873a8077008400e8b79068212c2017c00b005a33fc2fe88ba805300bc43f81c30881009e51d808f012601e2012c159092a266a00dc00b05561ff447b401987fa01ca005c07b0036374c01e81b10076009c5be800b004a34046f386310a4e33541dd8b751b3a0b4c02680891dde013c7b3804916e6361c10d806b043a012c75986d900e23c9c526805701622a5474f8b771c22244c47180050c0617fc014864906ca017c56580650a5a0ee46258019014e016c552404b8096006c6808d9d05a601246c3821b00d6009c005802501123bbc6e98a4d00ae3a7c5bb8e11085e0014324404b96fa0de400d8dd3007a06c4318807b0a4e33541dd8d011b3a0b4c0248d87043601ac10e804f1ece009c005802501123bbc5ba8de700762dc47938a4d00ae073c74f8b771c2201c41b28005152a2b2c02f8065079e0ee4296404996fa2dd40d48f27009e3d9c013800b004a0224777801b1ba600f40d8863100f6149c66a83bb01320bfc0248a4d143a291404e8e9f00c2175c1e3826d00b218fc7598057174238440368b9311c6012c0288a3c8133015c5bb409586ca017a027c099012a01340058a4d143a29145be80610516174c30185ff002a013a04cc05716ed0256013800b004a0134044801b1ba600f40d8863100f6149c66a83bb16e2293474f83c71dde34046ce82d31b0e086c03581cf00e2015c7088b77000a192421783651e4e2b2c1e58a1d148a2df4030828b0bfe180c00a8b7505fe027452a8a3b167e379c01d80650a5a0ee40538aa50f262042026c057012a2df40058b7516ee0e040e0802511d6009c026809c812b025400d803d0c6201ec2938cd5004e002c01280891dde38445c986d916ee00146e98d011b3a2dd45be894b05aa361c10d864908160d940d883bb04ca01c41c088cd01323c9c02f4095804e002c01280891dde2dd45be837900ae2ddc0e088cd0aca02647b38f27013d015e01280271476002c59f809500ae081a04fcf79003600f4318807b0a4e33546808d9d05a62dd40058b7d013e0b546c3821b00d6374c0028e110c920ffc0d883bb043a2dc401d801709e63a7a04ccb7505fe2df40e08051117d0136012800b167e009c5be855d047500a66e980990099001e003802880ef001c03b409d800e1d2a025c0070095019600380648003001c0004017800e005a04dc00701b5025e0038354812b001c26b4093800e0632047c00707b5015e00380568117001c5734089800e28c2043c00719b1021600386268103001c58a407d800e2c3a03dc01b1ba6379c4608d0105a6367203cc993001501ce17a807080d7374c6f3852700d5017664c87d1035600e202dc09b0c7d00a602d80290129016e59f8b1717b2015c03b80ff17ba26b40a14041804e1fc45bc4037804e01045bc402986da064c0c5803f16fa001c01b8029099a26cc44186fd05c500fe003843b120e)) (q (ReplayFast.packedGroup 4 0xc7088b77001a149c6e985371a2e197419280d3191606c41dd8e9f078e119c16b837d012200145ba8d9d0f96252c2c085890b0e15ec04685ff0a5e3c9c75988850db6238c33a8bcb178a037403980010bf6042c19c8d870d1e092400a84990d820252000c00b00062ddc0008006801f002c233800316ee0b5c5ba87cb129603942978997074a2de419c80010bf50026005800316ee2df40048b790002003c5bd80110016000c5bb8b7d00122de40078b7b0002046c2fd401180162df40018b7705ae1c4461b807f02360aac1f3864b0106279a007c00b120e3a7c1db80031c222ddc0068dd316fa14dc68b865d064a00245bc863119160f1c0008f6705ae00142cc800f1dde119c0088f7916ea36743e583c102163c9c0378d870db63234324801680232dd4005800316ee0b5c0048b7916fa00043e5811b0bf5003e5be8913120e00245bc800f001602142f9800316ee000416b8b7500622bec3e58033129603e4148817707aa2e3c2fd85ff00220fec1998281050e300c1e4847f01b201a2007c00b00122de404285f3011216644838e9f076e000c7088b77001a374c5be85371a2e1974192863119160f1c6f38f67186e244c0028f7916ea367407c829107823c9c57080110c7e0fec03789e70db61f7404d8d870a662002004c00b0006) (ReplayFast.packedGroup 0 0x8762df46f389130012241c0078d030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40804000804800000404000840000000000000004a0200000a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40804000804800000404000840000000000000004a0200000a4000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40804000804800000404000840000000000000004a0200000a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 77, 85, 87, 90, 154, 159, 174, 182, 207, 210, 219, 234, 243, 250] 0x40804000804800000404000840000000000000004a0200000a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)
