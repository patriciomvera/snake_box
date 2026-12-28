import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdb5af24a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x121812)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x19224444809) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe75c738c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc4d82302)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394568a5)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe0dba24c)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2b45582d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ce394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb4561234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xee5d53a8)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be36c6985b)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2bc5582f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdd5b3364)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc738e3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xeadce252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe3dc037e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x133836))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2b45282d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x124898)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744680d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb8569236)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf25dd256)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234466891)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2c45788f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xdc5b1360)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1d439863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10813d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xce595242)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11e23445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1298a2)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b635c69893)) (.fork (leaf 0x10216d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f841) (leaf 0x114621440))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622bc568ab)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe2dbe24e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102175) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b45288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722844c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4246)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb6565234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x6a054)) (.fork (leaf 0x10f1a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021f42e83d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2744d895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x111197) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xecdd2254)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xca58d240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe5dc4250)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd95ab248)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239452865)) (.fork (leaf 0x11718d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15629c51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11d80a)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1101d9)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c436851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xcd593242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19226444809) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1b235c6a8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe7dc838e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11f88e)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043f879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c578a7)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12781e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2b45582d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10e1ed)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd4da2246)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb5563234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12b826)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x6604c)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021f43a85d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d197) (leaf 0x140850))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd159b244)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x116a2b)) (.fork (leaf 0x19626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb155b2b4)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12a824)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x120890)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x101163) (leaf 0x128820)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10815d) (leaf 0xd85a9248)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb956b236)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x15629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e434839) (leaf 0x110619268))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdcdb2362)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61d439863) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d239c728e3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2022043c861) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2ec578ab)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x148689510))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe35bf24e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b899)) (.fork (leaf 0x10a175) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20230440841)) (.fork (leaf 0x1da2c45688d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd65a5348)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11b806)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844e891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf15db256)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc3d802fe)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13583a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744a88d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe05b924c)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac1782b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xeddd4254)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239c72869)) (.fork (leaf 0x10f195) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcb58f240)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da394668c5)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xe65c5388)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39462865)) (.fork (leaf 0x15e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbc5712e0)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf55e3258)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b846))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x10e1d9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x103145) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121892)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba36c668cb)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xe7dc8250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a626c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11f80e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3945a8a5)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe0dba372)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2b45588d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2744688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f891) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xeedd63aa)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12681c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc39833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1101df)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b235469895)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120810)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe45c124e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x10615d) (leaf 0xd7da8248)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb8d6a236)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c828)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234466851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x87)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021e43a859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdcdb224a)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b45588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe95cb252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043e879) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe2dbe37a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x108175) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45282d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22844c889) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb6d66234)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1422744c821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf0dda256)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f636c6589b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdfdb836e)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd259d338)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x112a23)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xed5d3254)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235462895)) (.fork (leaf 0x1de1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c728a9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcad8e240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba354668c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1458da))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe65c5250)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3b472865)) (.fork (leaf 0x13e2444788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbbd702de)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1662ac51883) (leaf 0x14a864))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xf4de2258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x85)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11d88a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b124a)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xcdd94242)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x129822)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2022043f861) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e81d) (leaf 0x144858))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe25bd24e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd55a3246)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12b8a6)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x6704e)) (.fork (leaf 0x10e1a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021f43685d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e638c69873)) (.fork (leaf 0x1422744d895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x110197) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1962ac45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12a8a4)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc3582f) (leaf 0x130830))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc9d8c240)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10c163) (leaf 0x1288a0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10915d) (leaf 0xd8daa248)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x10f18d) (leaf 0x125643274))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb9d6c236)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16629451883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43584d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619430))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d81b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xea5cd252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043c841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1722dc5a8b3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xda19426845)) (.fork (leaf 0x17a2b45288d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x124818)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da394718c5)) (.fork (leaf 0x15a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb7d68236)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc256)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635469893)) (.fork (leaf 0x1da1b43584d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc4581300)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f636c5d89b)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe05b9370)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xee5d5254)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x115195) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcbd9031e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3946a8c5)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xe6dc6250)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbcd722e2)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27141f1c9a31596267a1f0c8eb11da091a1edc86107b50f7e45488a314490f761e5884307b7219412d43d98c4e23b42ff43d7941e1a84552869a87630e741d889c307a10f5653486f887a31ebc1e7c93912050f3640a8819048d0c46189831104890f2e50c883f039a210a1e4c2e905de09221dece8d1d390a6e14d8cee876f0a6c67643b5853633aa1d9c29b19d10e9614d8ce684df09bc5ff43a384de2ff21cdc26f17f50e4e1378bf8872309bc5fb427584ea2fc21c7c27517dd0e3613a8bec871709d45f5438184ea2fa213bc27717a50df613b8bd086ef09dc5e7437584ee2f321b9c27717950dc60058bc286b70a2c5bc435985162dda1a3c28b16e90d161458b728667042c5ab4285850a2d1a192c28516890a1e1438b38851b0a1c59b427996520a3413c8b1a862b0a3458b42fd94161eea17dca070c290be6505855285e7281c29d42bf940e13d215dc58d13e21d42156c30d04890aae507843b0553188434f42a7942e10c4152c29705b90a8e2f185e514490a863d6893912090a7e12f852f103e149214ecd031a0a0a6614c8a168537338c0008ce4852b20244068a248513053c5074283941a19f4543867a85032d3c5a8827d8a722862047c551011e284213bcbc704c22f2213acbe517ce03be3168a0f01de18bc508427397aa29445eb426f97e609945fa410d976e2ed45258b928017002c5d28bb280170a54086828b16f609fc5b6828916ba0a145a6827504e609dc13e828104de002c74d8e9915b9002e0058aea84df09bc57c428185022c0a13ec27d162109de13b8b2084e709cc598427585062cfa086c28b04fe042c1428287171e2e445bf8b7916d22dac5b08b59168e2ce414d827904ea2c6458d8b1516120434583429b9652171c5924295851609fc0858ba117462e4c1498b8b16f22dac5ab8b4f14822d42149cb9316fa29245bf428d851a2c1412e8b06851b09d4584428b96de098c5b8427f82160a245ad410b85160a3413f827904ea2cac5968b2516322c6c58a8b0902162c1a146c28716750a2e1428b4885130a24143828316790a261428b4a850f2ccc0018b34850b2d0412f8b42850709cc13f8b2e84e709dc1398b1e84ef09f413b8b0e84fb0a0413e8b0085030a041418e991d2e2b6a141c00b15d10a061378af684ff09cc13c8b1c84e709dc1398b0c84ef09f413b8afe84fb09f413f8e971d2a2b6213fc00b15cd09f61378af484f309cc13a8b0a84e709dc1398afc84ef09dc13c8e951d262b5a13cc00b15c909de1378af284eb09cc57d827504ee3a447478ad284ef002c570427584de2bba139c27304ea3a4c7488ad484eb002c571427395e209be5048aec8017281456f400980122a14005426d80122a0c005426b80122a040054269801229fc0054267801229e40054007801229b40054005800a28d40034265800a28cc0034263800a28c40034003800a28bc0034001800228b40014261800228ac001425f800228a4001425d8002289c001425b9416281c51042499412281450f4247940e282c50e4245940a282450d42358016280c004421993fe002a10ac9fd0015084e4fb800a841f2784005420d92e6002a104c96f0015081e46d800a84072364005420191ae002a0fac7d1000d075e3e78006839f1f2c00341cd8f92001a0e5c7c5000d07263e18006838f1f0400341c58f7e001a0e1c79b000507063cb800283731e5400141ad8f22000a0d1c643000d06863208006833718fc00341998c7a001a0c8c639000d05ee31b800682f318cc00341778c62001a0bac5f9000505962fb800282bf17cc001415d8ada001a0adc56b000d05662b4800682af159c00341538aca001a0a5c563000d05262b08006828f157c00341458aba001a09fc55b000d04f6291800282771484001412b8a3e000a094c51d0005049628d80028247145c00341218a26001a08fc50f000d047628680068237142c00341198a12001a08bc507000d045626b80028227134c001411189a2000a087c4cf000504362658002821713240014109800e131c0024107800e13140024105800e130c0024103800e13040024101800e12fc00240ff800e12f400240fb800612ec00040f9800612e400040f7800612dc00040f5800612d400040f3800612cc00040f1800612c400040e7801212bc00540d3801212b400540cf801212ac00540cd801212a400540cb8012129c00540c18012129400540bb8012128c00540a389320022050c4950011027e1538004813b0a94002409b8546001204cc2a10009025e14f8004812b0a74002409385360012048c26f000101fe136800080fb09ac000407b84ba002203cc0fb000901de07c800480eb03d4002407381e60012038c0f1000901be067800080db0334000406b81960002034c0a30009019e04f800480cb0274002406381320012030c0970009017e04a800480ab024c002405381220012028c07f0001013e03e8000809b01ec000404980ee0012023c073000900de0388004806701bc002403180da0012016c06b000900ae0348004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x190e3218e608d3b190c72f428185022d4a2f5c5eb16c51a6634c8a0e8d2f06cc52981b68d2b1ec4423468f9aaa0bc46ab4689990e1c6464446879b4e219c6d4409b858e026c16446818d7605c412d8005049119ee6648255198d19e664a8c97190e322463d8a6b18e519ce43a8a248cdf1c24508461386a6291c1ae45bd8ef21d122cbc58d0e8910ee21d8a1689b30b3c51c82ca82ab0554507449190c6217c5124385942207840ee437d86f60d721b8ca13045e088a1acca110a9e0fea199c439081509563bf8a1304aa1e0c508419f942608dc10e419d833e067412242ff870a0b862a785ca8527283c315855085172834070823d025d09fe281827785c2285a13ac25d09b103860708613141909ce2488a1084df207c40d82468217355417f8d56801709cc1be826f04ea0a145f1827706b20ccc005810b04fe0a2c5e18bc505260dc45bf8bb70b2e2d421b8cb5716d60dc45bf8bb70b7a2d821b8cb7916ce2ddc5c68b9d174a2eba199c333170e0dc40868b9886b30dc40868359173a2ec40058bc486fb300460642739842307c1be8c0f04e630421bec28517be0e3c1d183479802302a142c37d068e0a1c5d8828506b22e7a1a3cbc1050e2e945d64287850a2e6c5cc829304f22e0a142c27906662e2213cc3470cde19cc14282870cd609e2339c28116a919be2f58b648cd7285c3358b250a062c8a335ca0f164a0174591466799aa001c66b46599a22001468946539bae0e246ec464d8c9a38cc4af8e348c9b283471984251c69190e72e89b71cb5190673e826d1cfd0d6e74280091d0d0d661998b8d06b617ac13f8b6886670d643208281066519062f58b6683ab0754508463f942218ac3ba870e83ff321c0ff8c888bd72d7c0478b6088372ed45db85f10bd6096a0a8ca110c561dd420d414f941e053c03981508c7b098c124463b852209c231cc81d0b5118de3d788468c6b139c33f46338c421a72288c3690a2216d2318c57309c21362317c8230a5a14922e0c5c10b6918b6077808f0e0e075230dc5c70c2b15c42b982468c0b14cc12f88230a821292300c1c9038a17f650c85f9159221122fdc905157e241a2fcc83d143105e6507855102f21a6a2fbca110ace17d604582488be7369c6d4887d143117be4cd8ac913450ab618482ac83bf077c50845ed886210222f4c7790b95025e19380970659179e506841d0261179633c8a0c8bc7283c0bb81910d31171e2e781450b5b176c12d418182fe060412245a9936623744d245a5881e106451145a3883a10022d0c1e301b606da2cec0eb03a9166e0c080808b33029c05582448b2b0ebc1d682448b27201c408825a8afb28643d888a7103a26cc2b4456d9432210c55f8844828b173c0a285ca8ad70f241644569907e28622b3c1d503b601d42b2c1e50491158e2f685ef1449158649d8937126a24e412d85e70bd228922afce19127a386a2aec87910fe096a294ca1904b614a41ed88448ab721e443a887f04b61ad45124553836228fc0da45518d2e283a29dc8e9080107be64381ef191114e636186c71449104e41884128a5f1f5412345239cc6121c732451b94261d6c28d45218d3e2a3434e451f8eb61d1a28ec86f10d6096a28dca130c9215d428bc77908fd145649f89431449144e2998a188a2314cc50c42df85be285a25ec8cd0979143e61e8c528a1b321c0f48c888a17191c1f645098bba177c25d45078f4a2112282ca130c921d3a27ec3a708620ffa27ac847143105964b584d6825304a40b2824689e728443c085490dca122a10ec21d142505d623181b482bf05d40af44eb8c9e137e30385fe897b1e1425e44d787fe29ec20144ad886212b2155c4390555135609f814b0ba1134e72382691c9108963ad876b044a284c268ca67043911060a48440832f284c1288196899f386470d89471292096a229c75b08a513364cf8ab91349132e6bc8d8e8993378c1338de48987399c26144c786160d4a262c711142112c650b843905bd12be2cc859f096212ba24ac4951ce1130e24a8e6e898324dc49a8a2487130e2450b44bf8aee16ca1f9c6470c4e0fca25ec9eb140112ee4e589c5144912e650686850d1619fa25bc7810ef21e1c0cb8a10896b12c42e8421f9426087c532821a89671d6c2ba85b289632a342e944af8b32167c2e844ad872e0ffa255c9ed13961df450044a9941a19e40c88676894f24a4568892c8917122c50844a58ae21492251c60d04b5127e2938246893b1b442ff448993ae122224cc6490eda1a9c34f44978d4e1aac51243ef9c320fbc70d44959cd609ac73644938c56249a248c7810915123e37486e7048d12361f0899a8917273c244c62b0e111166416845888ff1d2455c874e88db172c54c85cc88d71b94371824688d31d6c2ba85b088cf29d41aa44658c56283a0cbca13032e086a0afc15f0ced1166415824688a7284c3b5818b0439112634b8aa90d3111162d88a990b5d0896509876b0449110e5068677155219d2220c1f504b507ae64381eb191110fe3d889b3120110a610f8a1287bb0f7450c421b8436284a213c7790e91106e50886df139e1c22209c82f048d103650b82e314e60b7a171c2e3142d101e135848e87fb283c076843305110fee50889d10e110fce13086d70c0a17fa1f8c9b913390fb650786270d2d08960be822487d7191c1ec43e9935a) (ReplayFast.packedGroup 6 0x210e01d802e838723944738246837306e40e18926908336d46cd8d7d1b0d20fe50c88a70ad120f650986490eae1caa41dc415072e17b241ccdfd1c1d0ece6f98dcf076520de6d58dbc906b360c6ce48339b06365a416cd5b1ae11f0e14e8d448f8334c46a246679a62352a32cc6670cb11efe6468ca28f773234654479f8f1231da3cecc6118ed1e6e6308c7c87230e44629437386e630ba3cccc15185d1e5e1b98c288cf7305461443a587161f0c6d6438b87161f046cc438b87161efc6c2438b864a1eec6b94325864a1e7c6ae4325853a19ec6a3429d853a0c941c583a519f10a7614e8d32864b1e54192879d19751e563c9879b19491e4e3c88799191d1e463c4879718f11e263c4879518c51e261c8879318a90e461c08791187d0e061b9839118550dce1c08373182d1d161c488d08d031acc0b486808a97284c32b87790b121d1224ec65511c20984313860909391296416852b04be1b642a584a489d7098447386e709d513e63c484f88a7f235429f455993b615623e6c9f511a51ef64fa88848c9b27d43de455793ea155a321c9f31105185e4f986168c8327cc4b2427984f21f32146c27917520a343268bbc870309e41c086411755134e26986428f8b1f1432147c989a61f22415c7c50f9120a670b8e24904b3854712481f9c2e388a408ce151c45203e6fc8e08901737e470348099b8e0eda403cda51b71200e6d18db88fff36946db47fd9b4636da3fdcd791b211fe66bd8d8e8fef35446b347f59aa6359a3f9cd531ad11fbe1cd8d3c853732bc14d47e999620a6a3f3cc8519311f8e6418c988fa7321464d47d198b631b2005c00b18951f3e0058c488f9b2ea41c042798f9a09e45c247cd97022e5a1adce7506b50e8e739835a871f39d473c43479ce639e2142c28518650c561428c3080170a140058c34850f0c5460c42858f9a0d1c1d1838f050e0a145f047cd862a30723e5c31518350d6e73b835a892b39a424a46439cb2190a3e4ce570c851a7672a869c8f8f394c34e44d39c62134a3e2ce2f09a519ae716866a8ca738ac33545eb9c5217aa1dbcdd5076d0ed66e983b48993374426486531bb913262648de88f8736543e0cd810f7f35bc3ddcd590f3f350c33dc29d1a5d0e6e67f839a872733f41c9438d99f60e3232cccf707150a761d2867b0cb233d414e8d068cb3196468a467b9a3e348214dccc305350dd665f8374868b32f41a2466799720c921d2c79d074a199c65b867b1995199e3338cd88f3b32843cdcc8b0f3331d43cbcc5f0f2b31443c9cc3b0f23309c1c8c37318250e065dd828c86e719343c8839107022f645dc83728f233004602464d974e19065c08b9485032c5414043bd96260a021adc3bd06b61904741435b86b63a2a1dec3bd0c9a1904740464d86b63a22269c4d31c8a193471d44d389a6393a335c66b1c86193471c466b89a639322f5c5eb1c82193471b45eb89a6392a1dbc3b70ca637821dbc4c91bd90ed61da86531bbd0ed62648dea87670ecc3298dda876713246f3439b87360ecc14e8d0e8767196468e439b9a3e34a21c9c39307360a74686439b8cb2346a1c9cd1f1a4d0e361c68393053a342a1c9c6591a310e3668f8d2487170e2c1c6829d1a110e3632c8d168717347c691429b85360e2c33d8cd28717199c6704375876e0dd433d8cd086eb199c66f4345876a0d1433d8cce868b199c66e432587660c9433d8ccc864b199c66d4315862a0e6c1438bdd07190c566008c08851b0a341c9838b06ea2f6a146cc01180d0a061a285eb05020c9414683150cd51e3e71e843b1c7d144e28984448ab721f42ad45678ace2842068c26101d20342339cda71b5217cc3394637943221c431b4633941e1a94319478d94261de42cb463b800218ea3c5c3670a2118d650686a90c6918c650989f10b2d18be12f862e8b37097c2b8862e8ac7097431844df84c2137a040c25f011a02022b0c25f0b3512f649a89370ac61582004c0090979142e2858a0e8f0f097c25244ab801212aa3c2c9b511ca26721ecc26107b10fae13083ea826716cc54885b8826328340988a4d0265057e0af8a0c87e723b41f944998932283a23fc47f1425029613180a48d371a6c50746a18d42283a387c70f14211c2e3858a10800f001c3c7469f8d3e283a33fc67f14191e0e000879c84d309a44bb426b84d6278a3bfc0050fa5126e136849a8adf098c2b7477d908a28623b8c841143109c6000827085f3023c17c475f9086286228cc0030a311d3e13080d0872b099c1ca464584ca1912017c25d005d03f613280fc888f09a42234137826e28323a6c131141904b60968a0c8e9704cc5064135826a28322ffc2610bfd07660ec8a1083b7076c50841dd83ba284233ac675141919f633e8a0c8cef19dc506474984da27ea172c2e5142d1d1e16e8a168e670024500472b8e9a284a110c2211425088e1118a128a4b097c29247298e9e284a38cc749142512863a28a1286ef0024250428786ee0a1c5df8bb50bc22eda143cba5050d14766d3851d1b511c465098747155a1d2a097c12f14191c364e786df0bdd1c263ac85370b690db61b688a706ad1c1e50780e905111c1627684b28e0327c41a946ff986e1ab461c46f78742091237ac00909411b1e50786a505511af650783d702f21aa412d46b790e621ec512466b8cd62c9a143c2871759))) (q (ReplayFast.packedGroup 6 0x28644dc8a2894432864510877092eb284c2c189f10e211ca62ba87288f1f1e3c5248a4b1aca35dc6af897492df1e3c4b747c58f1e1f12404ca4910110ece5258a49076517ae3c785ea8993292426447cb877a1f2a32cc6770cb10a761de867705020a746a5438d8cee0e323c9c3bd05021e4c65443938cee0e4a3f7c6770fdd0c561de8314850f0ef4143437385020ef41b94285877a0a123e1c281077a19dc3e1479f877a0a043cf4791877a0a043c8438b850219dc1de838a864b0a041de8677064a35c23cbc281077a1e5a3cac3bd05021e5256dc281077a1e4c6514391877a0a041c84381877a0a041c0410d877a0a040864789877a0a043c48c7c8fa3002c3e8482b8f1e20aa269c78f09a51f263c787c88cd71e3c33546538f1e194a407ca4b101d202e525880a876b29241da43b7949237241db4ad9949637d256bca4b1bed2b562bd857f048d2306460874881d703ac3a74ad3825e00cc09a45bd8b7a284a564ca13082a087420080b101661bda561c3a10dee0ab405880809117143464a4887820613fc2e346359116221c4d245e5941a18d427386a90bc92afe1bf835295771b6c36e8a0f0eea18ac0dc8247115e044c1494ab58ee22aec3af4aaf9042208c1234aad939e27fe4d989fe8cff283433f85e595421792513c8ab144d2aae01d8876955309543c081da867f321c0fe8c88866f0cdc19f8a2295470bbc02082cc953b1b7c4e8899a9527284c118821c951f28444e7862b0e1d17865db85e117692a2e5be857916fd2a160708611036d2a0e46e884b120d2a060e182470f52242a53fc1c3128e091a53dca1314f309441114a778f5e096a539c281077a0e0428783910dfe3092537c41d14db100453e84028f670bac1768a2289bb1ecc13e8568811302242b4427589f6137413a4a69810e07940db4a6594261c643958589091d298e50b8d630d1d29766af868e87df1e3c70983ef10521f243298a5b892a291e3e384c3148d29663858aaf0cdd0836106855a94af0d9c233c46706ad29461c48746928f26cc3e7c7a91201002e1de87cf14a2308c52789470015294618a800a949f27d46074a4b9bde238c6f843bd97aa03845eb428194960a0427783bc949728341de804b050129266e688bf1b95291e73d835a928f0a1c142487b928e28622c5c431081504f62c5850110f504ee37f8c108073283401c841701be04ba02bc13d0276172a01ac057006a00ba520c37906bd28fe1c488cb066128e62c5850104e92826504892e8f4f1e9c4804a378b0e162c1234a35807200ba519c5d1022e172a518c5db09d22524517ca8f0b6528b62ee85df144928ae2ec85450ba928a650c87b3144f14dc2b44a21952213d250fc5d90a8a17423c3c5490f0d2876506895b0c22110a45fc8bf1431286e01e802e942b153c23644498892283a505ca0f0d4a188434c4a098396249a503ca13046e10a2502c4170801280e1bf8612940326cc50c49759aea36346cf897493ff23744cf42f585ea09224feca1304a2086a4fdc6a504b51a9e353869a87df387c71083ef1c1638323d0c7a10f05059e61b816718710a366438721191109e637f8c250cf5043613c810d051927e66af89f79a6a3522360cc370d8230e24facc3702c230e24f9cda7068636a24f1ca0f0c4224bc0d0869e93c337fc70649df8f6e096a4eec3470745265e50782930c56265a4edcc370d7630e24eacc5d18c9187e5078a110c3e1c3c0cd869e9393051c12d49c788c2116a391cc870e4632222aecda70aba36a20abc4f502ae15a20c9c193032a09120c4c187031209124ddcc370d6630e24d6c7b11215265e08c869e92eb201c42088091b86202c1da89749317023c19349838bfe091a4bfcd9f1b65046e091811b0d4125de6d98dc28cef33c446d8cf2823f19dc08f867c92eb20446fb896f12e7380c4b8ce111c3d25be4158653092a1f1c1a384c3074525b638b825a92cb095c511495d8c8e192c123494f98ca31ea219c43307fd13962728246833324040cc890882f7068c0bd870e929b175454b85ce929313a42ed85b6928f0f6c12d87ab0ef9250e20b8400927f17642a385d0924b28643d889c30ad1248e45c84ed123f14dc3b385b0923710e41ff4911942218ac2a789d70cdd23463ad88d091fb176429885b490cf212c43348fb883a2834308895f120d14461b385d90a2123b63ab850491d302a4056824491cf1d5c44d875091b71ecc50c4675920e212c08e81210ce9236620e8045058d235e0ec8a5503b5235612388af04e9234e3ab88d18c921d42461c43b0805170629685c10f0d22ee2718274916728440f180e5108d22be32b8655048d22b625e884b09ce04ca451c08f0b95227e12882269137194432782469127151438e870a910b19a433689009107283c1eb86ab0d4e12ea43ec15b02ba001a43dc4e504e9158618680a90ac121de1648a6f059921ce50881e501160762438c14702b2174226fc64f09bd20fe50c87b1107d21be29985d90b6921ae2c688ab0a6617643ad85b490cf242448387ad0c1e096a42fc8df11c2091a42cc7a70f05215620a840090a71204243899a909f08c4057817d044d212e49c893b04b5211e50881dd1486077a421c0ad10851bde1cf86f68fe31ddc50847eb8fd61fc44804561811a02142b041ed942203940f681d8908b283411e80d5025d) (q (ReplayFast.packedGroup 6 0x102a038c07300e204d2414ce0b16563844414896f0abe387a027ca1304a2086a026c04d009e0752030c33100c20c9a5d9c22f113d2ec645c84ed0b612ebe4dc8817133d25ce21c84d68ff334d46a78bad0fe635dc3fc8d8b0ffa367c58f8db310222cc44b9896e975b353c53143f1903a0fc25d5c9f1104e266a5d4c6871b25275664a86790d122752230c46108fa0c2c0c5845a974f26dc4da81ae9177140445d4ba3941e1884357869e9743107c20a85fa9723107420046c5986e1b1461c4acd8a1a3242494c6491722100222fc45f093523b64938acd12511d2e3648a130eea1d2c54f88ec973f1e04315871285eb157c70e410b9aaa355c08582f4808f26cc02346a18d421a7c02e843b0e8d21ee081810710f52e763a9875d14492c0e5818a189737001412d48d393e21b544694b99883e105420e8a7714192e5e4f8848f008d2da6120825504452c0e58183dc90c328644308b6893bf277c4984b95883a100207bc0f301ee191c303862517092e4620e8a0c971f27c45784b8d83ce078451146d98dae1b6412345939aaa164c6ab4b8b8d4a19125afc84703c617da543cb5f150e21ba56bccb5048232ca142cad7050a2e246164285850a31125c4cc37187230945308c22970f35b41878d6a917715fc45d4b858386260a47fc6110f6223fc5668900970724ec50c884b0a660f725c0c43b07fd03ae0bf83ab01d52dfe21d8431125d1fc612a8227043e05f43f84b7d91ba2ada5bdc903157a241a2c2c5850b12091a58ec52d0a49018e0318065163a02925bccc410dfe2dde6088799141a310462189f5184619ea268ca13015e08dc214ca1309a210a25bac75f06d12dce509822f031208723d2c7a504de1e0a0b4ca0d01b605a409a489f82fa227a5b8c7770aea17425b7c8d716db36bc6d886871b2620ca5b5ca130462166410e467d941a1a94306867c96d31ebc5104b6786ca288a5b2ca13046202bc10e4b63941e1e041494b61815e295a5afc5330bb216da53bc9b310962a0c57d860d14ed0ea61d483ab0ed52d76035876a8fcf20743f34a6b990e07e464447e793662ada3e9c7e70fa6321c6448c7f18e629ac6384b5b914e2074450414b8b66052c2d84b598022005c156829116af0dfc1934ab7933a2adc4d2489393e20872407cba515160432405c91314221304425891911252026404880e876f0edc407438d876e202a1a2c34507190c5618a8c4495af0a14623480f95ae203a595cad71c090e6e2648dab1b810e4e1c98677073634fa57bc3931a752b661c98d388993132456c43b59b8a0ed23b5c0b116551ad650c855d0d721ad4339424184821dac506440d881a2bda540c9b315010b7650b892f125625ac14c82dc964f040459347a38f6a1e8a106c18d0ee506860d0820c96ab08c4057889e95eb207457a4b3d91722cf2394ca130ef21ca209ec64b0279221e080888696a70dfc50b48fb882a23ea5a8c8ed14252d3e4d988dd1339158e280856295cb20bc5724a45948a284a55acab514312d360558a34832b0654058830d01010bce13e82f28f331f2c3cc4a5994b228425a5c9cd13492d264dc89a0968f27444d04b4587520eac1224b438daa26725a0cb29123d2cfe215843516592bd64f88af4967b14dc3d889c310912cee2c18b398eea1b7c4684b37902e27344ff4b35939a0f8a599c41508012cc66e183b4965f016c0174b2d846608a45114b2b81660912594c4ed09de0b1a593c84b0c1e240a304c6090bfd2c9649c87b712552c8e504825a96431ecc1674b1f9012202a281c3810722143c4fa8c2280bb01742818a0e963b014c02f81b2963736bc46bcad91b7e132229ccc370a7230e2033c8d71421019603280690365018e031806703652c662da8a870b6d27ee35489fa962f1ddc3a84b158dba1b6c1234b05937e1d22523cd9f12ef25dc1da47a390be1e8c3c14837906e0eca1f7ce011c260fbc4148dfb105620e424a8e210ca6291a297c7d70a5d2a6e5078b048e5722ac4504137941a04dc51d81348943284c2508a9b0e552c4e04f8248962328446388689161f31ec648497395ae25ca513c9b9144d07be5138a1883d707bc0f58a228acb078c2b24489891228421fdca110a9a1b941fd4b0d936a2a0a458c00d007622c233ccc970cf231c463d4a458446291410d4b0b91ba29c6425892e84ef285c13b8a7105bd2c264e685a8916309142cc802e851b0a34391825a8b3b22c427685b28ac7192c2b14485942212142ce4427884e284a0b7c341080d05ae0b5816f14452c1e56b8e02960b10e41444b038a66096a580c52d0f52091a195c32d14e20caa28fca131136147a57fc299052e2bf64988aa512552bee4d988dd15e52be63ac85370b612bae506841d15d52bde16f82e308760a644934af58daa26e44d34af392062a844844af18dbe273c4d34aef90fe212c576c003067a0922575c045025d141e50c88a70a0d2ba650c87a9136613d2573c7b90f052b96472883c90b3035411e81ae907b1f5442c47a7848e070c3d3474b907a284a023c8dd139a269a018c04700621d2a41ec77510791dce4e7899a8d4f283c3b986a695c722e450c4171986e30e40b48171049116b62ec85ac952b173c54a85d291a71de44694ae192be100a02ec05d142d2b7e2bc85b4891b273c2464add974a0432213c58d084d292e132825a9493) (ReplayFast.packedGroup 6 0x2e660fe8b990b692afe187881d157d2e1e278812e95af22fc545cc0b06b908ae509822b0496088a4eec1c912591b36366878690531ea40f747f9807a00bc16b82ca8f8f19ac3e487c7092a130c4ee463b862218ea17ace0b1c1a0bd236bc7c7098519de2d685c502f1148e21a87b28a070c2c50144c9970e148c3fc43bd8a4620a21d9c6d71516140a1d2cb870dae2a2c2644281970e2a2c36b8ad7076619dc14083bd074a36f23c7cb870a461e3a539c6d7151629ca4b7c52312dd20b65c3882c853b1b5c5458ad705391e4e54586d70f251fee5c387fa89972e1c265437395160dca3e1ca8b0dae1f0a3cfca8b0dae1e7a3c8ca8b0dae1e421c5cb870dae2a2c56b838a8f2f2a2c3cb479595161b5c3ca4adb95161b5c56d439195161b5c1c8438195160e02086ca8b0219143e36b850e8f131b5c54587888fa31b5c3e8400b8dae002c62d8c6e892b148c24a44c38a46130a606cb871ae92ff636b8c5897f71b5c62b4bf3970e35da1bccb6714460de41ae4bd997de2f641674bef917213c42d84925917224925efc5370eb22f5408e85b097ab1d643848bd502652f6645f8bfa834718840d18ac09643188449d8ac092db2d9c59047158e2a25b25ebc5370eb215d42d685b90e122f560258b99917e0b1a06bc0d70e9d2d4e1e58b53117e22ac1ae48d986ce23625bcc24108510c9636b8b87151635041924a5b8a461f2452d4b498a1a31c25a1ca0d01b604dc03c81b495ab324c62e879c866b0cd412447bb8f760d12561c0ef0aa12a264da8b42884310840974387870e0dda530c7b117a9281640e8b488a47148c73189d91cc9148e2918a109323320433c488b915e1de43a841fd8b6a2a242dc41f983fa07e412446e19432204c455875e8daf31340c28c4e831b28446398c7f111506160c68a130dc20614508461391c610021f7cd5505e2355a1e7ca1906ba0da45ef416b943205ac6068aaf0dce284c5458bfd17de2e1c0b58a1903ea2f640c28c4d039e3034187881713322abc1ae861306a6364c72886d70dce1b8c5c980b3193e31cc45f8add174a17e43e585e106e6350413e8b7918ae28120b5ca61039e07d450c8bfd181a205c5f7830f06ba0da42fc86131586090429b827d17260d941b08103020e2e646c98d6b133226447138bd9030a00145098c9d0dbe1d6c6398a0d07de0f3c69681b7056a0b142b281e7142e04b40b5802b086a09da561cad514c32a2c6a08a1717fa30341878a19102e2fbc30981cf03ea0d741b485f90a6e2e4c56e87cb04fa0d941b083530206041c5cc89991ca2364c6b5825d17b206146268195174a17841b98b7918ae29840c286df0422100c21d84350856305c5044a61993e2814639862b141210ec4258bd6940b2f640c28c4d18ba1f4456e87cb050a316463487d318ca320433c87e919560dd41c9850d161e07d46d48d7d038e355c3fb84cb0ffa389c5fe8dbb17b2061473281070206133c7058ca7068a2bdc6a68d631aee362c6cf8bf31b66361c5988d75076e357c4088d4912de34dc70f86591c221efc583879d1bf629845618a05181d305e5c68c1581de211a56aca1301ea03cc56a86570ef211fa1f7c1f51b5235f45ec850d030a313462e87d10fc60a6c56e87cb050a31646348c7f192a32ac1ba8393038e355c56c87f509961ff47288bfd1b7639946088b7718ae2984587879d194e1efc1a286591a6a199c5d68d5f1aee35d46c58d871b3e366c6d98daf1662235c1db8b2b07de20dc6a088330f8220b2609c5650d2d30360e781f51441302e16a82ce94cb1de453246d389021b4a604c0430ad5301e5838e10980b012c1634c038de62c3a600c93912111d9651687650b392ff65fe81f5039e28825ffc7bf0cb1012e277804b14192fce0fa8da91cca36846d98b31076e20a446b8daf1b36364c3db8bf2810309142cc831101012ff640e8a1897f7012c2d84bf98dee10025fbc833106d2fd649c8af2879f038406f83ce83af0cbc5218330838f071c0eb8afc961f31742868c65161d29865458bd9030a31345f3850f186e30e45308c230bc22e941c84bf392722bf25f8c0df14d107d60e481f515f929a611e8a6897df0dfc50b4bed883e100a5f5c31906a5036650b84390e8d034606c80d097d3285c21c874697cf2a2c5d285e10701077e2b281de95bb2a2c56e4be598ce31ec56641cf838a073c57e4be395b235325f0ca1911722f7e29b85f897bb327c39e8c9c97b709144e3c08d064d1b4e1ce830b138d1b4636886d3048d2f66508862b141210ec5ec41f3879207cc3d94ac7943217e4563877097b3286408381031732100a5ebc10702062e645e98409141a1bdc5794bd59432229c27a413d8fae04f242ec54f10b92f4e20e8402960328645108b010ad92b064968ac1125d2f461bd836306ad2446508878112212f3e509822f1426062c10e4bcd91b6289a5e5c5b70b6a2c640258241025d2d9e1b08b6694970cf443c8a4a9793283401f802b02591c4650987590e212f1e1a28c91194d1c6e38d8644978b01e41244bc380da07525e0c17d0445289e5138a18977f286429b8bbe89932b5c26483bd0cee0a041d28dc0868b2b5c1a2465995ae19621bacad706e91fa656b87e885372b5c14d47c395ae1f0a192cad706492efe50c89b90ad12ef64d48a2c9777183c2d64a4b949609225dcc6f7082a)))) (q (q (ReplayFast.packedGroup 6 0x15ec58e48b1982228345ff8adb0e461f564e38c368f4b30dc3598c38898f0dfc263460f8c1e191207dc7d501f61e9207bc0fb0dc603da3d1c0f501f21e8a3f4c011001e22c21c9c7e907250a6e14d83928fdf1fa43f7449585361fba1c7c495071d0d1e24a83468ff72fcc3fd4bfd97e636325fdcbf31b150c5618a8bfc850b0a145fe4375995a0dd25f2cc4317f527664ec848714212e5e6538a108103064c0404b5f904e2e5a5aacb5f14212c9e6228a188b2f165c5094ab19562284a43dcc8f14311b4e0c186d288c3042443d43998732118245dc6571175234e2c688d291c3041459346eb82fa2d52366c1850dd5182647086088847108c64b452b8a561b32492c92514311d2e3a58a1289bf1b6c470862909bd0bee07082fa85fb0a6417e4ad5986a2b523dfcc8d14311b765f28ad48cb31efc32c454d91ae20d46d743bd9b0e36846d988350779122650886dd0a9a1dd42444ca798e606345f28ba39956329c1ba8cd88edb283c3b68ba29a2f13fc2e74d15917a2c1256dcadb0cb1274e6a68d6283bb1d843aa84c0834f28440c181a703b91cce4e98732823b0da408e4bd997b20b2a67fcc910f7525de6d08976986b33fc5f243018602159208ecaf90e12047461a4d0587b6212c682825a9a27123c0234c35938630d23c9cb210f262f5a610c10318411e4e4e18860868b1e4c1a24bc1942608bc5e04d119b1235f441a4d0f9b4235f46c3456f8a8e15ba686c50108d52a5e2d68a970b8d342e3fe8d9f163e36cc598896f9c1637ec2af896e9a13143c3cd47bf8f3e14343df4d078a021542261cb071bfe38447068e1f1c3a194c2614d058f6e1ebc3bf4d039422275c2a787810c5629625bbcb7717f530366b08c0c9a0322d43844cff899e3242662c369177d2c4e58983308d3b13fc2ea44c389a617ac24a869d071e130c1ad46cb97e6331231ec19104b5045e09081170d31133e3448c7287ef1b2c32c43f59c32386c26783f707ea18f267ecb93182228345d285e1076533ee443825a959b2b3450845978eee165a67ccb2b1c2127061bf89c08d97332c3df46098d96182267bcd2d142e35043478c8a928325045164c6d98da16c267ac5370bba1d8c6054cf3982228345078c2513ea3372678ca13015e067a677cd4919c50cd60eb8061066933b656a850d192110866d38da906830ce41a08a22870b28340228420849f2844127838499d732ac1ba4ce9866e0ca2525c3431495325e1b28c96962701840248b12988331045fd4ce7880e0c740ec4bdb855a2f6a672c45d08b5271e3408c3886270c4c4e34ce39abe3032670c0870791337e151884a86030c045c64cdd8cf6143a02fc05f00d20caa66dc30b1405336656c83450991335e0ad8848877b2cc46d783bc99ab11741a0856d04fa14dc0d9c1b1149a06ca669cb9317cd33462878c66999f0a443b54ccd974a17843c443bd91ae0ef2665c50f0f3933262848132998f369c6d489f3149533163fd878e8e9b0b14161874c99870d045b34cc18d3a130a65fcd371a91292e43f8a4a997b14cc43f856c95872b0c0ec4cbb9a9232e66cd8cb79abe30346c341bf837a06fc1934cb595a60922659cb590ed5297652e8c0c988b26cc6224cb189fe1a62657c99712e132a650b828f05d20b8a652c00505192c4661b8c3902e2098c3594ad598ce2b5230fc61f141d2b566388b1118f62b522fac331065a0a3c2fa4ca3994e0d12021c04305de0b2a650cb93174a17843cf4c9b97e636343fd8a5b9b3e201c4208b1f166220445838e111c3e194c52d4c998db20fc201bc037026109c61488270992f08fc22f4b238ff200f41a582c693f327e46064a3b859e28ec16647958f2a19624b8c9e3164525be4088b0712e225ba647c7b11366055a646cd891b3635f45b646098c52182231dc63b048927061858367015e0d7a1b7c03b005d090e121836f08bd26f64e089bd14492ac63bc85bd15621c62416c9c312011f0e3e1882d0d1d322e3e0882c92171ebc48549df9096277a3bdcb7506ad01ee10d807b04391cce3bd8732906f14dc4dc83ca8f8f317c53a8c5685030a041c58d930d0e20da17ace0b1c020bd470687c6990b27144d2420d831605f41068a10990713845574bf79b262fda63ec4e718f3176c09947a18f6a1e8235ec6c7141e096c27f86bc8f8f38843e346d194261b443884c77849a08a41114c758b5a04ca58ec6dd163931266118c49141d31be07085fa98db04742da4c63830a1b7c10e822f1425318604b856693f3350450b8d2d0d1e27e262fc8bf11560d5262dc8ab0b612c762a68b1c98931e5c6244c5987b614cc2b64c57917e22ac1ab4c558496089a492c5371249314e3bc8370988f1edc49c8930817302e46234c5181660622627c56503b13136509817d14f5312e4f982491393369c19e8da8808f205c023461f8c3e18fc50489c90cdd3126287813b076529766a08a171a6e352452e4c47816e04ba576cda71b5227cc576855c8f0f14b43c34c458f6215a261fc101020a183c5414c3d8f5e300261dc7af0b5930d65908c3390c22c0a618c343049130be24384810b511ace35986bb04b530ae06a80ea9853140412341f9990e07e46444c2790c22c845818c218b5a221c27f8a97952e175260fc0d50e9d30762d685b49837045c090869a9833098c12d4c17855a0d4a605c1330096) (q (ReplayFast.packedGroup 6 0x151426242bf871e0d6a04bc4810622116a023c3a31095009e0138439142d009e023843b141e1f8453e802711c62c8450687dd0ef215d46108b21117226cc6194027941a0b543f080470fba0afc0c183f9073a0ebc53e83ad11c6283c21d8481061626cc50b8cdb098e15e401388b90f621cfc4708b3d19ea1c242d685df1802187c0fa4027941e22e42bc837f0ef21ec44d9873f141a28840ab856904fa009c00184ff0bb613a409985d50482023c2d080970659009e189884b12122dec4ab861902ee09942f1892d00ba0a641718bdb1626009a30cc25b0c6e21e40fa82fb0656186404787cd0a12272c3a285d08c3f255c25d42bf94fa238c507843b141a284431582bf13ae23b43dc87dd0eea12244578293132e187c2808b14857f284453e8a0f087628343c087dd142e0dfc50888e313661b7c4e782bf134d1f761d783ad0fb9133e3dd84cf06891f865068b908fbb284c3b58bce8fb30a6442883308f7b040461047939b5e0ed216ac2d50872285a39fc951126a2422398ca1304a22f02013c027026119e650787791a0d180e48c86988bff2bdc6a6456d9b620ed227cca0f0eea195c2808292867322bc4c142d5808e249416a42fd90be20f412342d5808e0b5427c856d0876285c215843505fa0e7419c88e30b06283c5908779119630844e6893f13bd0ce618584811366285c1bf88e30306283c45387b1141a298441f815704fa11340d981e303ca17fc0c181b316f603840d78241047e08bc5c689750672263457f81d685fb283417e431390960c4c5bd45ff90962bbc00185f4812f025c61843139096189c18941c98392096a2bdc50d0f7633f43ce456d8862285a27cc2d50846284227bc0ff1422287c46688c51015108e4d98c42874714cc43288488297052c12d434797fa1fec68543138c06277412d42fd8802107216aca0d14262f3c08742bf941e2844315845108aa273c4ca88ed0cde0a644c54047941a236402341518f522b9a023c2bf141a011c50b87590a6e270c20e843b086210e4507815111c615d43c98bd517b2176c2ec82d105aa0c2c5a9825b1096099431083c9125e27640304151883a100208ec6030bfd011e6088287050a002c62e8c690fa6011c6dd8b9315ba1e647138a0d1a5a285c6a0843108721a3c7058c231afa157c33d8be518ca320433c87ef0fee132c08e8047141a107450b84390862283c15f843b02a2238c2ba87791366115456b8c2682a31074200411d9b26131c0878c9d19d62b646a68d6317f6367c403811d073a37ec5d28cfd163e178461a8811194634d46a48ce31b0e21046cd8b31160e384470f865309a60d1c1d18cc10bd638747068dff11ae36bc5b689f3139233dc0b88304823b10742004065941e1de450881510c56265c4e7854512e1011e50680470a6e0bf415f8583083a1d645ec88ab15f2012c1638a7d0876285c21c82d105aa283c032831311c6160c08e431389020c4c591859480cb0bf447182bf142226cc5c7404785fa29f447188ab057e160c0238a0d083a10ec50b842b087210d450789b308ae1134228845513e22e3c4508a1108462c8c62283890b2a02340ec81db01de09540328583158101962bd8065065a08ec66a8b6685fb283420e8400857f2834509810f179d04563158a08821f02c405985951721011e50b8a0d022a0bf41d683af08aa011c08788d9083a15d45458bd506d2176c27c410f94261dac5e7404785fa238c08a8a0d083a1cc446c86d513e2011c57a89c5141a14dc3ac8583115616d45ec85b117be012c08782bf058e13dc3de8cc50f5e15b40ad8207026222040248a4a8e63283417e83ad075e284c3b58bce8c9b0d1c1d1457b883a28ec16382d505a215ea27cc53713862be4025810f057e13e43f085690f521f6217eca0d083a100208bca130daa1d644ba4115822a10e450b4115822a283421d82fd0c9a33b447183af022e1154228844d08ae0eb420e8a17085610d446c84230aea0dfc6228065048208ec526896d036209f45ec82d106622f6c66a8b2315ad18fe3b58bb280cb283420e8043168617d4032824907920a3c165857b862600f42ca4115941a0bf43268ced11c6115408a843b022e283c4d9841d142e10ac21a84230aea31142bd89cd141e114422b89b3083a10ec4f88b23008e1654374808d03b2076c077825503722d7c45781130aa115ee545836919b1045621d8a0f136610744e78b8f0eea18ac49781b9141224ec08a8a0f0eea15ec50b88af1516265c3ee4115822a285a08bca0f1366107450881510dbe273c57887750c5618fc49781b9028e212c46c8997022e22bc39f87310a5a302a68cc171188133b650685a2822b273c08a4cd98ef2309a3eec369160519362188a1685fb28345098bcf17220eb41d7876a822b10ec21c8a0f0c56249c0dc8a0905fa19343ee87db022604541494ac19642232c5608c21127e212a656c9bb0b5932ae2878b968d5f1abc3588a249837283c60d869c994f22e42718af88b9b01742e648b18f3a2ffc19f88b0992f1d643944c8f821a19ea646cd6317f529e65098a78988b079c0f0896c988723745c74a5b97fa296a61acc5d18ca1e6c6764bf39b4236ca0b6cc3702da30e258ec667181a35043e0430598ba1e445ff8b4915b50c065c68305060107ce0c8890283e307cc0f887b2938f041407f8b028af7) (ReplayFast.packedGroup 6 0x1c34508807d087224f4160881d109230bc0c28b3d00da01ac4b58387055e100a1c3c87314220b9413b8093049215942418b5485831c34508850d18e62544151817f10a22d7c62e8c2f00fa2cf45d2810d0f960a146348c7f192a1f443f186eb193a33ac1c989b310920614036824f11c6236c57985a9122e382c6dd8af51b26157c1bf8e510872280c5708a571202163c6be875b0ede197c7138403181e106416082791a5a2b644168259070d1dbe5088c2f136621240c2887308fe095445981d507920c8417247538eb615d463e8bf5127624d45a3884b0b5a14cc5438511026622f445a88850ea60c3c1ae47538b5212ec3b7887d0ee11b0e00c82e68907050407e42a382fe0f144f689e713e20dfc0bf88e311b62bec4d982a312a22ae459b8d9311b62bec49a893d126e24ec2af89b31bf6389c4f88dbb13da279c3868a110a1a31cc0bf807d11c6394421c86eb10a2280c64e89ff08062b844ec89171afa240470580e10c2231743e887e317a6210c59e82c1181e06040368d2d174a0a1c0038495021a0a1450242a38eb615d425e8a8f115a04cc45f88b5152222141ae84c1061e1dbc43e877083db120c1c340079422369c576855d0ce60c740f181ed01fa0a8c3a9876f0d86001a386c9510dbe05fc47188db08721c344f389ed16fa15d426b875b0dbe2bec26f8aad097a29f45574b7d90a22ab25b5c83f169e30bc0c2806696bf1b545a9c9b910912d1e4ba8afa80c71594031824882ff10e41ff40d182fe034259ec56110860912591c6df168d252e4a58a2c9627091402d83fc9613058c1244ac584aa09445624ad780b20b7a45bc8b715ad2c0e2c688cb0a5e2d6a57ac81716112b5e4f389b10e912b163ad857508fd0b9e12483c900b20b9a0fdc8e906ce0d7a0fbc1fb03ee0922560c279149e3102553ce270ca504862738133024219fa547c8ad097a14cc58c4a29938628a2545c60d1276241253ec4e10265018e0438062905b37ec20f840f084213246518b0f180620b2530c05d04ed281613c8c69031a2c3c5d149df926a24dc66f447988f20e1a4eec0dd04910cce20e83328487106412142798f32310413c8be4932f257c204492783c6249a3dfc43907fd130e6c987bf1082235c1da84c2931725ac2fb49839c3e194c269864d198217ac70e8e0d1bfe235c6d78d7d106925ae02c82ef04ed25464a8896b1306236c1ce897515f5260e21c83fe92eb160c3ad886b12db31f4425496b92a21d6c46d891b073a11542ba8afb18fa212c54388bf06fe0d724a8c36712a201f422a83af11d20dfc1af495188720ffa1efc3df02ad249e06e85529087016c42148e186fe0d7a458c39d0811214640e830f140521264d08ad1133920fe46e870c907b32441ba480b92622a9c49648019a9a1fcc2658d35099235244f9810b0f1d1f8606a876a8e9b13a42ed85b28aff15fc653461f9096240a29dc9f11409122e5628be0871f358c3fd4123824610e450b41a397262e9465085e1026f2ffc34483048247284409b86df034604dc507896b1422048c3c082930a0220842354123941a04dc0c2812304aa0dc2091c13703460e3c40e8a0f12d626646dd8a17193e30441438c23185a2834509818519e22b7433d8be5142231c41428c6b18fe2754675822f19fa1b746518af70bc208742bc8e27141e18ac7288817061e20844e788dd0d9e11ac6c98a09125e3174088837f1276187c34c8a2b06ba096c69b86b302462eb46a08d570fc234b416285e6865b1ec44004137865a0e3c5088a0f12d604dc3ba841b91ba05ea196ca0f026e068c32b8655155d09ce506823d15d505a633781690e1d04de09b8a13141a2f3c087417b9422273c507862b09162a3c4cb8169828e106a09bc1a3102e364c40e8dbb14220e3c4e7830f1ca2327c5098a0f0c56382c6088287184630b4638828500162834713843b045e2e943c082730a8a043433d8be518d631fc3e9832d19d60e4c20e8b610a7633f44978a0908361b740bd84ff19461a6457b81690d662bb409b80df1bf6157c6be8a1709920dfc696874d06b91f866088287050a002c63587d3092a1fdc3fd8a0d0f4a1acc28786dd194634d46a48ce317fa367c403884116620edc4b7841701be04d23e6c7230d970cfc3ea46199a9a352430c45938216098c2c94619975a1b2a196c9d5065a276c620438f8862285a0d1ca0f071e186421d8a110c56275c506891118c61e042bc854f0e162e5447189271412068c3dc8d0d152d0cb664a8ca5065913de27b8b028e8b308412d4637942e35043478cee8c3f2e4c6118a0f18e228445d28cfd116118662188a168bc71b7c4cf44f78f562882262c6cf175d0e3e0138a11071e1b7c556441b925e28240bd825a871f283420e84c5071e009c21d8d9318220a1c6118c2d17262b7433d8be5142231c41428c6b18fe275400587d3193e33ac1c98a0d1426389c4e78a0f0c56382c72889b3155a157c5be88dd0d9e318c4978a0918ba02c405987810af224ec5d28cfd08361b744588ca31a6e2bdc5d68d4f0fe61fec27b8dbb0bc62fe46fd878f1a8235222f1ca170d1d13de50889cf0c56237449788ed112e279427b8887161513160138a11098a1b7c55644c5941a284c5088027015e318c55643a383122daa1c7c431142d0d6e69a8cba865b32544ea833f1a310c4e45c8bbe85ab))) (q (ReplayFast.packedGroup 6 0x554015828889d31d642d985b509d214c44254a9d830a1b7c36a85a114212a4e45b8b76952328343ad86490bc919f650686490cf9077e0ef8a10951f27c44138b23159e2a72545c6d5150b26d44cf4a7d93661ff252ac3af07fd178e20a839d08010fae4e785e2854f285c1bf82a68623181c1f54011802e00441888481064d28fe20f84008eff073c3bf4711942615d43884a2798821bfc5bb4a059846283c5068c0f0dfe33721ecc6e707b1262e56a8c3492df1e2465144c39022130a4b2cdb111ad0c1e26c8bd8860720744d988ab09b90c060f181e506020c0c183824892a3107400c801b1811012602482e2929702740498a3e922f286440e8a269203284c457878c91ff08f42b2806301b6154a47dc4c112b21c1a45ec245165d22de3e58a0f184a30b456048ad98ca063464089d4915314dc45585b49137017415348438af20d4a416ca130a360394507478995ba1f2c6168c4118ce1e2456a83448ffb27c440e899c868f37ec1a347bf922e382a208c411080505de0bb89028a8714cc66b85b4899f1e44267452598e62b6a0b8c5430a49059e61b8c3902e2283437f8a0f02ce2c223b9c6df0ee51dbe4e68baa8ebb06145494039941a08f401c404f94261dac0c9804e8a8b273c2a287128e0f22a4582434595ba1f2c6168c410cf6143c61a8c5d0f220d145a487ba8deb10742c54417882e162a2ddc58f015e11fa2d7c8b909da16ba173c9b305cd001e003843909ad14e6077892c82a322cc0a8898a88f714cc2dd443f924e018a17bc77911a10b9e0e1899c80bf017c0ed417f99ee20ca072c00712e502de1c1847b0de9016626c81630aa61a5c06e8ce0800f246c47180070eb6145c17b89b3087214e44ce89a5156e06143748a11090e016405b8ac511660394147896b0bed039617b89b3000e246c4718539156e26740c28a110eb6145c4d286e900b202dc56288b306fe05fc21c80e5087e1d6c2ba8c7d000a0ba417344ef8f5e2fd205bc9c5139615d43ad8651016e254c3318cc885cf0b9c27782cd0596144438342e78aea1d6c09982e707e11c1e20f8a7685cf14244a981f680b30bdc4d980071236238c29c8ab71422267437489a50aea1d6c28b84391396016412a8ac511361ea457d84bd12261e0c173828f12d615945b5808f0642174444a8a0285cf14e417b891b11c626cc003899d0dd22adc5088059158a226c3d48afb127a000459e806b14aa0dfc17381e301fa050406c405985ee26cc003891b11c614e455b8a110dd6146c4d28487133a061421c88b305ce0a3c14885f7167a016438342e785ee001c29c837f08720b9c21f475386f60d7a29cc75b0aea0c3c40e8a0318fa0dfc21c8ae10a711b0e0b18a84887f20fc50886c3087d14e629c8a768ce316b458c4483891e267221fc5650492022c5b542e788720542072c2f71366001c4ce818514220dfc21c87b112b610fc57d896b17d20544070893d0aca2dac04582e7116603942414271861209c20a8c2e902a1108e40e84228cbb132c3fe42f785ee1d6c21c857518fa0dfc185853914ee2b8229cc5750eb621ac288835c8a2f256468a42f78f7e0eb41d781fb86fe0c2c0fd416385d20bbc0b142c1875e1efa12cc56505ee2e32127c75d116d093636086c504b507de306893b0bf507c6126896482c707dc0f84151851e0b92048c8df02a1001e21c87531ca227c44f389ed157236ec3b7830f000e058c0488d7d09ae100c20f8b3713fe2ab46c989c513b231cc56e87cb050a002c508850d0fc6238c4d98c3d0abe37ec3ad8e2702fe10e42ba8c7d14ee2f4c0828263150e18142888c0f0aba0fc445c88b50f8e09e427784e11a5a14e4635818d059a02dc3f783c9158a22cc416817d1c16334c64e8caa82c710e41ff40b78aea26cc3ad864f0cba226a003c76f115a1d4c4f88ab913da279c003876f115a1d4c4f88ab913da279c1608972800f210c5d2800707420ab2003c17f11b2303c14382850016043413c8c6b0fa60d9c55188431a5a238c1878e271b76394421c8dfb13662cdc2af89ff155a364c4e2818d13b20ab452b8b610fde35f403683ab00de01ac64e8ae10806382c6758419081e2b641278757187e23ec49a893d000e18444d9810d0a3602dc29b8c2510e60b341ea867b079203f428781631871001e0038b96849f31cc5088b0f049e328c26489c9084209645aa42c191c60c3c7138dbb1ca237ec4d98b3713fe2ab44ad87b10582364c4e28a1118e610fc545873f15e631744ec80e1127a245c28686eb0fa235f43f18c9d117a01b40378007174a04343e5828518d231fc64a8ceb0726295c2c78517161e328c57b868f0fea132c3fe8b1f12de2cc46d98d9f17f6358c6a08d4c8a2f1f2c13c8ac1181e30b432f86710a2e309245ec091167922b621c83fe8edf27c43b789730aea1d6c63e843906fe0d742888a7715c121f616582ef198d197653f87a90c1a197457983f1129604ca416ca1101da0eac1d4804d0a362c4a3b7c9f114051d4e4f88439131e26041bf830b1406131c1ae858f117e1d6c63e8a870ea60e742518ae08ea710e41ff470d93860b02254c5750eb612a41f844a39096241c61e84a287e31d6c63a43878daa27c41f842c192b623fa151c565036105fe0bf83c505460dfc0bf88e312a2236c4d98af30ea605fc47188db12a226cc57982a306fe) (q (ReplayFast.packedGroup 6 0x165459b8a18838f273422c8501129a2a5c2c484bd038e07d43bf4b17816602c42ca8af514311dbe3bc87bd139a1dbc46588270c7624fc5a5884b15fa1ee43db848f04b61404590894d12ce121a463c5df118e174242bc7b704b616b442b8170878f34d41e34b1388722b82584c7790f79216e2808a968b131edc2c4479f8f3e14343dd485790b6215c2e84ab3815e163c1058899156604bc03e8b5c960b270c61e8bbb0bf50f1e31b8d86868b27d41a243c187820f1c0d7413980de1daa039c07302710bce1798a16805700ac4234385941a037c1c24a9b95360e7c1d0876a95bf14c40fe4adb81c20a0a56ac4150b152b165718bca9583105421c840a89b30b3c45f84d8956722645cc44d98596012c26c85b295530bdc507496387c2258a551c8630dc115be2ec88650add2a861bf8a169537100420a4a9986fe0d72539cbef176204ba52fc53715bd28f621d83fe944f24a4507843907fd1e3642588dd12051c3e50989290f19182640e8b4e8a7f2d3c50c43f38a7e28321eac70f028e19ba023c8b90f62205c4d9804712110f4e1e98abf142d0f4e51383670ece22fc29b844509c22abc1f98a0f0c2226d441086d907aa098427388230af214441e98a2706ce1d9c45f8537088a13845578a1701ca0fcc50743d394261dac304866307a62a0a304c6d9170a18240778a1104a205f4423418983122d92513c30f103a0d741bf8a169247236c46c45af92461d9c29b8a990b5d22c620a88b0943b2374544480d941a13b450e44ab92d212aa366ca0f09fe1aa41eb40b784a610d405b46b9901a1ae4366449b815600ec59744478d8230640b344378dbe2c5a11cc23909350b9e41082e6885b10b421b8a22812b025422340d7848a1bdc06b49c7939e268a4dfc81d05cd25be20e8045013525ae1878aad14310cce0728333141916d62da825a92c727345a58ab31335249e077862b153524162fb807116a923ae0be89268e9322e44df89570ec21d2246acbd301ca28321d5c3ab07fd22de120820b08fd22662dc804a90cf12042fa43b3915614b433840fb853223ac07d434f95ba0d3a0aeca73076628320a4c15d02921c2a42acac70bf20da41ae484596ea236c16347238a1a1c8c508482d8aee232c25a4789848e140446a4315862a30dc14282871822303c52f8c38884b2834212896282a3054450b44cf899e0d12254c4a9141913de50c88b909ed04860908a0c87230e443c44805872225ba29ec53d16ed1da63ad8aa285ef15d417b4733992e284a376c96b142d0c4e1898a188c7725a439945a3820e271a1ecc65507b1093e4b0824e81a30e8406845178ed2145a07dc0f501f509e65138a9283bf09e45bb401d803a00640b3401f8046007c0b34181942206040ef453f808a21120c9ca13032627f2016c2e5005a1d1a293c84b04b61edc57e420d800e28342d141718a4e05c20bbc93b02ee24ba0cec8dd136a219a003c88f000e2264376853f016202cc106819d002e165431d8a168ddb236c50c89b30ad111f620a8408841b14fc05780070b2202c4059820d113222744478b190dda28621e9c39f10a9067629f80b30162067423e80af111e001c2c88b190bb2176c44e8899100a165451f840107a629dc50c48058dda286233ec75b0cf911f61e98bf8833b14fc0ce83a907fe10c450b419d8b2214fc05980b1015e223c003819d06a211f444e8899041a02bc58c86ed14311f7e4ac89af0fbd1bb646e85d90bb626cc251895911ba17642ed89b30b52128c4a985088d9b259c13445d392d228b2232c3ff123611945bf447d830a223c58c85d90bb616544c6845b07fe10ec2408a11142e246c507862b1615067629f876b0162223c0038591015e2c6405983510ba616540ce840108b6276423e841507fe10ec51f85d90bb62c2c46e884b01de24c43a780e1120a07142d68621141e0b0450b45d39132227442489b31431156620a8bf88aaf23745a5453f942e20b450c453d8f9609e445b8a27181e30b4611843917a501be0378bc2895f2db41da4487935e2ef20aac60d0505001e44e800702aa283c50986490eb6109a1a7cc4914090bce1e480f282ab285c0038a1301ca2862015c15500562f12079ca1705c628f417240079432285c0798a0f1236227405980b101e6283c05785330b22238c37b8595000e10e43f38ae1158229da079ca19015e0bcc07980b1016616441068533113222741a7889511ba28fc27784a303ee221c63e84e707e209541208222869f06140c5884885e726cc50c420d882a2fe2079cac5015e02c4059889d112a0d4444c834f0b22238c17986f70b2a083407989b314310bce2c8889906a2225444e80af069e238c05980b10dee16541068559143103ce28085d301e22adc4ce89a51422121c4e680f305e613bc25789fb0946096c4258aa112b2254c31086450a1207a425a85cf011e2aa2079c0f101e614f429f85570dda0be420b86cc8fbf1da43a447db900a09a22acc52d0a661f9c4d985a915ea284424389cb138a12bc251884b12b625644a98afb145a1ea425a87db05f215643ef44af8006221c63e8255095e023c6304ac58a6e28622e9c5d9027e174a560ca11154631f2532ca6514250886120875b044116262d685889547090462645e981de2c2a2dac60d1505162642b885b0ba5105e28085890bd10a261cb84168057) (ReplayFast.packedGroup 6 0x84410b8a9b008e077405980b100021dac15381ad0382239407a80f9053206041d48b3c8303285c1bf84ab0ef20cf43a089e703e6098c50f81450bb2017425a82e3011e32a417783c90302038c50841f3942e221c425825b0c4207cc50b858900ba19f42848487133e165458b41f38b9e01743a382dd055625e40f9433d942e0dfc3bc8887067a12142ec85ad109609942b3848d139e165423245679422214c2b3808b1146017417183c8890b12d42e7808f0d1a1a2c2b389d910a60f54585433d942e0dfc25587790ea21d843aa833d00ba1d1c5f4843b02f6214c24285df0b5a172c35882aa890b12d40478484867b173c2e385df0c420cf42e5467d8c420cf22c4c621142e1d1c16e82ab0d6214222b3c37f090b0c9c50c830b169d0cf64b386b10d450a9e0d681c111ca00043bc888705321cf439d86df14220cf436f8779090a228c02e82a6867b1ed450b837f0b12017445185cf0c3a00b450c89b3185e2884194833d0acd162650b837f1422221c171874717d2162425a808f0322098c65482ef0792038c0c0461d887216220c8c43b1096064412d4589887617642d6884b03230aac4f1819112f6240a26fca0d04b627ec33e82ab15c113563108b0a888f238c200444189be28321fec6c5088d077650b81dd141e039450c43c78b2a246a1a3c3a9167907765078a0d142e14d20acc37f05e5051e62e850d0f29042e63e886b04b500a65a2802907f9001e057800702160ebc1d6876a8217163c1088217000e18746a08a17174a04343e5828500162e4c2f0837304f231ac3e98779110e389c2af88e31ca21be43958147078e2844639818d0216163c54d800711c618743bc88870df21cac1e38a11028e084410b8a170416276409c808f096a17642d6884b125a03bc3b78846821724c44768939109603bc0ee86930d0a16b413184d510e2211c611834f187212d464486dd02b211041ba80011b520e4c0f1810b0efe0d1c545882114310d1e62e879d0f762bdc6a68589068e27c431c8a18868f1fec7058d411726011c6c98a9b1bf6163c6dd876b068e1e3c0358a5d1a921e5469a8c0f1a5a107456247ad80ee32d23b7c0050aca28644d983d1187a038420f84ef15a51cae003861d0876259c395861d154a10ec37c858f0422085c0038a170ef2221c471892b127624e442585c7143e017450881ed06fe100c13b874700fe1dac03688470e251cae4e789d9142e163c201841f0272023c25a85090ec2279c68a8a188273011c10881388e3b1d844f388c08e27106418046f98752001a03bc07700e2211a30eca0f0c3a10e450b4345984a283c5068c11068918765e98a0d141e28640728a168b9712ec51289a9134d14d621c8bd28a3b048c50c43c7943e212c40542a184c605141e48a6082732d6409c41dd8c5628440a285cb109618b44ec8afc82b3189c443862d13b22bf449c884b0b8e1504614414b8a8212d2003ca17000d051e49d8621094d047e46e87ad054230040708ba6800f10040ee8a0f172a047c6968a0d083e2a6c2c788dd143226cc0fb8c3d028e163c4f8881d000d051e5b08ae30295047e0ee83ff087610c45ca8a0d0a3a31cc5088c23141e1bfc6078287185a31041e381dd141e2e545068757144e100420f8a9b0c22047c2c78b0d143226d436a86110eae14d437c814702b212d21e3cc5d161e0ffc2188a9b11ba283c5ca8a0d0dfe308c6078287185a310418a8c6b115a0dd4508850d00161f4c3f78c730abe382c200841f1c4e011c6c98dfb143235f40fb83c7141a163c4f8881d000d0f1e6dd8b6119421c4c3dd855d078d001e003872a8a3b283c31589cf11d9116642589df1a2d077648d8a16838f276424089a2833b211c0f28a1082e321bc53b4079833a176438e4047808e116448d8a16808f011c22c83ff0876283c39e87410e721cd44f389ed1722179451f80790862285a023c0af008e11641ff8431142d01e6506861d0b1e23744e68311038e311c30e8459042e163c12d8a9702e2140412380010f721dac47680ef0d0a2b6c3a7404798460c5450784590b1e2e4450686ff181e0a1c6168c4118d607740c68c7317262b7450286dd06ea284400587d307261de446886d50a1a31743ce87bb15ee273454d88dd0c3a2a4428e8a3f1c4e37ec50b8d410d1e35343fa8d630ff62e942f0879514ba2ff43ff807911ba2a440238a1880f333dc6c48da11b660e3403c8dbb0ede232c4c2893f02d6096a03cce0b0abe20446fd8d891b4236cc5988b071c22260a03bc07700f204d21e3cd4115ee35343f98a6309962fec6cf8807163e20446d98b31160e384470f865309a6193466085eb1c3a38346ff88d71b5e0f1c6cd485795b22bdc69687bb0e0a33f43ce471d8eb22b7a389c41d06662a4450741dd968e2374597845913a21b7c30e82110b1e285c3bb854f0b5a2a5c4638b7100ba233c48d8465124e283c0ee87130f7a2e0412d88ed0e3a1ee442b84c113ce222a5a3c459167a285a597cb2f142d2cf621883fe965f24e446e845913a211920a5ca0d15221d6c276814a8c3b285c22c88dd07fe10c4597411d8c3a0472597c3ff123610ec591cb21141d2c5e48d83ff141e18845bf467d8cfa28322b7c5330add084e0ee84c110de084c68a49d388760b923bfca171a82042c3fb4589942e350408589d288b32c5c39e80b30162))))) (q (q (q (ReplayFast.packedGroup 6 0x238c54d80070b1e2d8405880b3143216544d984ef0f52208451084cd0ef22bcc1018219122a1b1c35e869f09320fc4336821282732864506802b07f200044718a9b0416163c4d987a9104204e439f81710e6a27c44f38b610ed6043c03584cd117207b4097417191c62a6c4d987a90e7e2084506800101ea03e4105858f015e1dac087806b05ce133445c8749025e1cbc0f64139936620840f08d7d1a5a048401583f9008e0844105821700ee3044506843918460c540058a0f1c4e00046398a1115360a4c2af8e0b1bf6364c2c78ba5021a2ddc635818d0fa61fbc0b8873513e236ec5b0876b0272043c5c98cfd00d6022c72885e10dba2b4c09787ad06ea312c025800515b213240998cad0f3d05c650680f501f205c439d810f05cd05c6506817110422a6c3d489b3005610e450780f501f2048421d88e30526001c2c7888d112a04e408781570f42023c4df8779183606420f6c509009616ca0f0c8e313b2114426641c180060676070861e82e32a6c3d48a0d005610e450783f9000203d407c8121142210ec4718293042e082c108858f16c21dac09c810f00da01ac04782e70ef2211c0978c1b0e5e1dbc025861d0265048609080af016602c414989cf041608440b9802b0876238c00383890b1e10e41fc8595141e25ac315835d11da22fc0b8820b042205cc0e08aad143105c60b885490c5e28620b8c9cf141e0454315892f127616b427c8777115e2e141238caf01c2181c2a28a0d02a62f2a090c423143100ae058802a80df1d543b08a24805700ac0b8807f0ed5017e508808b08a2115402f402b824205c414788e3042e082c108806d033a0ebc16e802b075e01b40908171051e001c1c482170422284442381ed08062fb45e9840f083228345c6825903c2079c1338a1911aa01bc32486090c721cbc39b8707056e220a037c379063e0c8403742dd82e6271a15bc05d05bd06764d98a188057067401542ab9062222a090c17100fe238c003838913e202cc3b5859504c20aac4ec89cf02720c841ae88bf17da02bc39a87411536163c5e9812114310aae5f680af0e7a2a6c2c78bd3143228344d989ff187a07dc64183f082e30aac0b8845111c6276450c820b042205cc53e89ff061e0ada155c17108a2276447180070712011c5088a4305ba0aac0b8831b056d0b76197830f1402133215bc00707120d7420182e505610aae0b8845113b227c431c8a1882e30aac0b8872f056e0c3c185853e856f05c439680070712011c2c7832700c20cc40478a1913662864016874705ca017404f85d50492176c2cf8265149630ec42a417194322fb44d980b30556238c0038389042e08440b888bf11560ada0b8c58f015e05c463e8bd3141905c6057858f153605c45e98a0c856f0d7418782ad15e201b45088873108e078c1e482e4833322e43d8886f0e9a066412d42ab8422001c1c4837711c62a6c39e87390e821cd44f380af01661654201841f055609840368a19136630f4201841f1536085c108858f17a6235450684a90242283c27088b5155e2ab44ff8a11108e220c389827e855727c4201841f016602bc00387350e822a6c1c4858f055a0d7445f8a1902421072153c41f083a0486506812102e10a4e1d4843107fd058608481050d6605845074209941a138433f41f38fe635046a641dd95ba19ea04ecacd1945024e049809d0661076e6168c4082b311241498c148047285c010802302b1019e0338ac283ab09f42be41cb8b5a12fa0e2c24b04a6288a0c0c8df0f9d05ce0c286df0445052e21d8bd2823b05cc3568a0c81e31dc455a892280eb1aa428c406998fe325202bcd2d056d00463c082e0800f001c1d48b3d142d001e0c081dd0ef202bc05880b3000e0a640238a9b0b1e12ac0348011083e01d40e281cb142e10042018595087610e402b811d03ba01a4008841f080610ec02b80b3016210042ca80f10dd2286455789fe823b22bc12385010d36082408e84870b9d047646e8115020e015c123841705f2155430b8641021207cc5fa89a31206279c50c82fb0afe109203ac41f0ef2221c03a85d90b5a1884585843b080501d63bc8887096a173c02e8501142e0dfc3a3843b00ae091c03a854109a9015e46e83d90c4e23c4497401180d22a6c46e8181015e07742c78779110e02c405980070532011c02b8501142e123c1bf811d0396246449d884b0b5a01d41ea84b50672091c04788f504c21dac1568cb30022071c1f1873506ba286445f886e823b001c0ee820b0b1e084410b8a9b016602c40c0806900ae017450b837f0a0223743bc888705ba03bc31586270c42211c50882470ede01d612d85ad0295015e25588dd0ef2221c2e78145109601d421d8967090e24240e28a1711ba1de41ff8595099a015c45784df17a501d644381451096237458586210b8e071448489b3143101a650b89cf1422001c49089d903ba2a6c0c0858f0532082c1bf82a700ba14041718be900d2023c04584b51432176424788dd0ef226cc2cd88af048e0ce43508311023a038450685ad0d0230f420f813480d3011c1bf821704220ca40ed81d500d201d41e442a7939e001c48e89131242276454d88dd03ba163c3bc8887028a228c09c8a19147e246c4d985fb187a18f434c41f38ef2221c373848f02d6140430d814509a906b602e82e28303001c50b87b50b1e) (q (ReplayFast.packedGroup 6 0x8bc2f341fd919600420f6c6e50f0d07a64eb885c83c326cc39f41c7800e23820e0c3af183d067637b894283230e1c568853a82f3243c3014171945e16da0a9c5dd0ec6297a0a8c0e5155104e639081e9142104d66d388751b51049e6a08a170fee1a3a090c42b0821028650c80a1004d047e50b837f0549038e27f851880fb286459389b300f9028646d856881371f5c45d407d924615a203cc045083a0d9c04d40779426123c4804065941e308c37f81da80c322b4675405f942e0dfc0a84033845e0872015c95f0bd9001e015829300be2e0403087791536001c10b820b042201dc32486c711ba019401985c50b5a1dbc0ac4033815e2e4c56e87cb050a2e942f0837304f231ac030834f18ce264400587d3000e082c10b8a9b008e0a4c015805f0ef2100420f8b8100ee192403c8d2d0fde1bfc6118b95181e33344c5837515b207cc46e806500fa31cc019868f0eb6389c108858f014202bc03080070416085c54d82930056017c3bc8401083e2e0403b864900f22e5446e806500fa10643ad83ff086a0e24108858f00ba047c07180ef0d0a211c141816301c20b8c3a78cce81c7012c65488dd0d9a107c34f86690242276407189b31431038e44288db04e21dac54182630a220b3417783c901c62d52090c8dd08322c2c2068263055e0c041e48271108e038c3b5411f82662862050c5510baa18b42408e511a5a34d42af8e0b1bf6364c6a086191b7622341538a1880fb0a4c46e805f0ef201dc32480610d9a00ac5c080af0416001c108858f0c56273c0b98b3916c612645858465042a279c2e2854502a613041008b1880f31b1c57184ed0e0a11a42d6827d023d01de0158a0d17210186015891a80bf00ac48d8a0e806f0d3c3ce4033972617843cf402b91c62a6c2c7802b087604e40578a1900be283401b858f1536238c015843b027202bc50c805f141a14d46118032806f14d45074033806634b401b80af17262b743e582850bc22e941b9827918d604840c68c730b1e2a6c14988e3005610ec09c80471432017c67e86dd06ea2b6400587d30fde35f405980b11b7628442af8e0b1bf6364c10b820b04220fe42ca8e2700ee394403080b30162165472880af17262b742f08ba50f960dcc13c8cfd0dba2a6c6fd80471b26041407f85d90a66157455984c90eb2049a030c061182231cc508879f003a276c3d280050ede241442389d90bd101866a0880080bf26cc07284ef141e19243bc86c70d7a0fc4270848f062218141234037824200ac10b820b042200dc03e8061143100de01b89f10242284401588e3000e0e240238217042228644d98a7d103a071c22a805f00c2009c03c800311c600dc54d8a1914fa20744d9802b0416009c46d83f911562b4c0ab819c80fb0fe403b407981260922030c03713e2039417b8a0e806f163c02382110416085c54d8007071200ac09080330daa1cbc39d8037141a107403b806100fa01e44c4897b13b21cdc50888e3143222ac0508a0d0006010c56988db01c2150c30f40a18bee0d4400289d9141a10ec1c485f5013e024c26c85c50b5a14d40bc407d91c6114422a844d1332261450c88ab004e236c18180930a8606bc0e0890480f327c431c8a1880c3283402283f30b3201f41b382c6806f04e4247802b08760a4c21c80af0e761cdc3638a0f11c61cbc4f8800709c223342808a390d36222435587df0966072c284848702d500ce019802b11c610e40038a0f027202c405988950b2a22ec2478a7d143100ce10582171536238c01580af02e2163c1fc8ae300f2001c0158033027210e450788af0e76170c2cd8a18806700ac21c8a0f0ef2001c057804707f2082c10b8a9b052605c40598121087608440198a0f0ef201dc5068a1111c60e240818005020e24e43b7884701de01b42a8869f1616129c156805d13b20a6403085f705c61a0401b40338cee00ca03cc079006624e4050412798ba15ea019c0af00562b8c1fc820b042e2a6c47181710b1e01e40908a110a1a02c405985951ca2082c10b8a9b008e001c1c4829311c600ac057817104220fe403b8e2715c610e46118a0f085610d45c98add0f960a1400585e1174a0dcc13c8c6b0fa606346398cfd0dba0dd41c98c11141a36ec09c8e0b1bf6364c2c78c5d0af6215c0f980a11276164c0938293153624ec2c98e511c4e001c1c480af008e2b8c2f08ba5172636ec2af8e0b1bf6364c10b820b0b1e13c42d985b70e6a1cbc13e80331a8230dc6a681471ac6297464d4127825e038403583d90ed60ab4148835d03ae049c2f08c731422157c39a8d411a9a358c3fd8a5b14ba051c0b68b1106762d9a093c5b30e9a07f4271849f04b501e6518807909d22af40c840a18242082c10b8a9b008e001c1c488e3005602bc0b8821107f201dc57180b1016616542158435141a28442c781e109e216cc2db87350e5e09f4019813501c22dec4d98a18806700cc09381b7174e06bc2b28849038e0a3c187833506ba02845c641e191c604bc0708b7b136628620c8c9b50eb2240c2d980e1170d05c621d895b09da10e45078ae30ef2192438284690d8e16b413e811e827305c40158439141e04e4324843b11c62a6c00389f1105e28644d984ef0f522bcc49b89350ef2231446689750d7a2e7447d80ab014e055c24c8595122a18d20b8c02b0872283c09c86490876) (ReplayFast.packedGroup 6 0x20c0e785ad04ca188450583c900ba100c165840d167e236c1dc89d902de17f217ac251117e283c449842905ee12ac24f41cf94320f2c30081cf136227644e789cb0a2a14e40ec417589662e94042825118460e4419d8a0f0dfe02fc5c985e10f2e33444c8800b0fa6094c1258255117e09f450c839f07421dac55f839d1ca20e5c7058d7d082a0d241568dbb044a059401a844509ce13b4025836107ea331c696802f0d1e0d943f7805d0892282c077862b18e631ec28683b3069e132c0ba827d143226e452481ab07962f5c214417598ba332c67f8d3506b232343ff8175045e08146078c9f064a18dc6878d111b6636bc59888d7076e2cac4088e1105ea26cc6198bf682eb05d421584d6897f10ac26b417582ea288c5c68a53077611d467344b3817e0dfc1cf83a10ed622fc50c839711c612cc45f827d0ed60884222804b061a0ab445e821b044e00bc50787790c9201740b281a502b112ce1a98577150e086c13e8a19157e03943808a0f05ee12ac24f816489570f2c4bd81cf83ea073c3be4497938a272c2768577039616742ee85df0a12125c28a89550fb5102e21c840a895320d45b683bd1b4236d41da8808893f283c24dc7790c921af223ec2550ef2086a21fc397086211f2197c39d0815099e509822318a2087a11cc32f18822f945c481dc80b3096c425890a8083099c118823911d601641e4827b10ee010421f449597fe059c665448d9a122f1c19e850d07b1122e5d285e10f2d121646288a5114111c66658a4f06690ad615a82e488d3256c4d6446592ce254c134443793660adc57844258eb61412208ca0f0cae19e21fcc007044d09ae135886d10d2096a1f8ca130cae2ac21f6c76710190f666388cca87ab18345c543d392761afc38d417594462e340ba43b3942231cc2868c7b107904360868c4117ca2e246474391810a30b45f280651822323a1c4c389143108561988cd118221bfc10a8c0e87131ec44e1848b124901863e8806082db0ce419d87d3031a05b2150c2a1142d0dce042837286f335945fd43779aca2ff21bacd650ff507ce57b81f286b32bdc6a7434f95b207ca19ecc9319450c5618a8c6a80170c540054285850a31a219dc28518d50ce6142800a82bb05743cd433582ba1e72198c15d18cd0cbe56e879886432b743e5410d821a1e62085c58d02150c7e1c8879e862327c458140338066284a181c58707650c062c2878885f70e4426742e793e22cea14dc30b12d503e607c82e6850f017412a85ce83db208c0f6427984aa023c2ea42438b1e22da048c815012108de46e83ea80c31f4c03041df846e10a20b6cceb0535047637b8b3280c3018414d4085821a1f2a040ca17010a090c50b808106ce001c2334085993a1254042827915ba14f2042c285062a0a1c6118535181d01a65088c730a1a01a2040ca17048605b41438285023a2e9408681df04f231ac3f788ad1322317463382fb060208c45d2810d000e227c5028b910b2a0eb41d7808501010c061438285174a04340ef82790fde31ac4568c5d031a1b2418089f1174a04340ef8287050a31ac13c87ef031a1ddc4568c5d0d922644633858d19e61d5c21b864f0ca2104c295878511cd0c064f8858d11ba2a2441788310eb2222a17dca1118e21a2403442db8a9e275c5cf42d98e2e15ba121c16d050e0a1464f849504f2077c5d2810c82db304450b816d0f960a14005824305b2285c29a8c0e85b3283c0328c6b0fa61fbc4568c5d11a60d9c003846685770a1413cc00b18d61f4a121c16d0f960a140058c0f1822327c24a83010fa631ac032817d046e29e20b6cba50219047608e80ad06ce119a08ec30306220c0c3e5828500160bec12e8c9f193a126c5a68a0f184601743bc8c2d0b1a09e463587d30fde22b44c8818d18ba319c4ea81fd18fe31c408e8a0f0ef219245e9862b0876154208ecc110cf6143c61b8c3902da047451587d5057619543a0831f01162f4c121848105b60b6421a8ce8863f104c46e8a8885771d6436482ba862312543e5828500161f4c1808c6b18d214345bb8a9318ba1f8c0328c7309361d2a181cba502190c066388a1100161f8c3e9868918ba31a217dc7cb050a002c60781df18d61f4c24a87ef193a264424d8a0518cd0b861628d2c856f0bec55782e1056e26644c9881d142e131c003854b141e14d217dc2e10aea0adc4cc8993103a285c263800705f6285c507853485f719542de42e1856e284c40e8a17098e02c405985950802107216ec47119c904de3c88136856f207450683d3102e285c5068d7d0d1e350418788211046264c263837f10862664501851f000e327c6078287050a203c0ef8c6b172617845d2815d18ce2644675835d016202cc15b8d2d15b235346b18bfb00161f4c1c981270996364c6cf8807186a328c4fc88411b762cc41db8595166637ec1ff8c9f142e303c5068dbb087210c45078c231c16389c37f83050abe33dc26142b78b2a0b0c20042af93720faa153c41d0805046650783ed0c4e1a7c08c8970854b189c2754293831e216209bc1370a4909c650c89b30f52055a133c021003208c42b2808702fa1a5a12cc5f9158e22fc1ae421991b61ec446c41819386060210bc5010ef2253210ac9f5141d084e36783d3155908466068d410f81082e50887810c4a0d62101ca130a3603945074201941a))) (q (ReplayFast.packedGroup 6 0x96019800714322afc0178a0d11ba105406f87c7006a05f4369822f044e04bc5698575009600ec184830d136600945068039017a035c0dd8696804b0104019800714322afc01a86d3005e283446e89b3099a27344ec841502fa08bc11380df025e2b4c01d830d06120dfc0dd81bd0aca035c14780250652027c17140418d2e09f42d887350e5e267201dc04b045e001c3e38abf11ba0dfc38081c706a6030c4d9817d0ffa2d2c397844504fa1a5c609828f037d00d6019800714321f1c55f802f11ba10541bf86d51372292401a8415005e283446e8033000e286455f87c7149200ec3ac853701be0c2c1868b5f033a1d0c117803914e500ee1bf8b3307420e741c3840306a61fe415640358e022674013832e806700bc5068033045e10a2019c02f141a02cc058819c805f1054200839f07421dac01d8a190106042c507803302ca22fc55f839d008205f405f8a19073e0e843b5803b032a1bdc041810b11c60e741cb8abf006a283c0b280330ef21924366804102fa00140838c130aca0904102822f02b20174017804b06c20acc13b8b3f08ea118c0d880e101ba12e42fb89cf12e102fe24f80a306d60d8c427823104a61a5c25f8b8c814715d45434041943226e45af87430eae22fc50c85370796127c2884033873e00ec0ca8a1907421dac37b80830216283c0b288bf157e0e747288397082a0dfc0a282550496094c5338ba502de046441b8a19073e0e843b5803b032a1bdc041810b028a2e94507842906fe0e5c1ce8e51157e22fc0b2825514ce105401a824b04a605bc08c80bf06c200140208103020e028c12080330aca0694012804b0566031413b8b3f08c605440d880e10971031650c8083073e0e843b5803b032a10a406288bf0482105437b80350216283c0b280a3028a0954125825314ce0dfc1cb839d1ca22afc5d288e3193e05bc08c8005008202fc0d2804b088a14b40818cc707de35f437f8c23172617843cb839119a231742468085067626446758d2d1a6a0d646468033181e0c143338ce31b0e36846d9800b0fa60e4c1a784cb0ffe1594286836104ba142c224824701de18ac3d08c73064a20d45b683b5076e06a444a8dbb02e906a6236808f03b211d459f84d6834b1594507802f059601743d9844908ea118c077862b10e627740d840bf943200d40818cc707de308c1c880850676283c37f8429018a2e4c2f0879719a2264400587d3193e33ac1c988e31afa02fc2d78dbb18ba1434019848d181e07cc18284cb1a6e0d6464687ff034a28640818cc71afa0b8458e8d871b4236cc59883b702e90696017805d089218ac6398d4114ba1f0c7138d87095105d66a08c8b1c4e0ef20b7ca0f020204143108a0b00ba00bc0a8c2b305c60a6442584a68233283c21480c5048205946be8a1902a216b46118391010a0cec50786ff085203145c985e10f2e33444c8800b0fa6327c67583930146090435484ff0232139c28c86990a6e072c178862b18ba389c2018dbb1aaa31cc2868033091a10ac6658bff181e07cc2108d3709960d6414e8c8d19c61ffc6c38da11b662cc41db83bd1a821f0a0a8c25b0a262a1c025802f00ba142c1388614828b0e7c1d0876b043d046612080c509ce1112085c25101ca087a041c973073e0e843b58a19157e00ec0ca86f7006a119c507816501060dfc4718397017e283c1128119143200143d583130215046608c8649046210a208cc4ed0aee2864453811904aa213a08cc6c70d7a16b423d410b82fa08c460940bf9432229c507825d044a15dc0be8bb1150e31f423e852d017e283c323895d0a5e03ec3d0825b1416017401782e3057102fe36386bd011a046424b89b113ca2584460408d8a5e1e841234083941e0e7c1d0876b08ce00ec0ca86f71432105405f86490852100c04188ab073e0e843b584670aee00ec0ca86f7006a286455f841502fa08cc114810b14320ba404680411681042e167827b008102fe1cf803b032a0e843b584670dee00d450c8abf082a0dfc05f805d195200bc3f4804b115615dc48f817d0082304c16782330452023426b40bf82fa2864471839f07421dac01d81950dee119c4558a0f02ca2d8c01a825d157e105423e850b017e1bdc55587e905ae135a05fc2250aee2a1c35e800500822ca41678445123e0bb4175852d1826091c2b282330f42056444a81c5114611d4033408d85da159421a852308ea118c0d880dd0776092419b840681072aac16b87e880830f0c1df8a49054500ee50c839f07421dac041846711560e841cf876b01062384156827d082a00ec1208231088a13b402582c9005e0b5c26b403b94320e7c1d0876b0106119c0be8429112605441cf83a10ed6020c44f8a0f02ca1fc421486490d8e119c2c6817d044e094c50c88e3073a023447082ad04ba09f455f8397082a1cbc24784ab0216127c020839f07421dac47082ad00750106017805d07ae1a9c0a286ab119a010450c824f0d6e141a020c041077e0b1a046c1ab070e10a2041c17d04fa22fc05f837f073e0e843b5817506a615dc50c8a870966094455f839711c6020c507816481070bd413e88bf017e0dfc1cf83a10ed605d41a985771632177c2ee85db14322a1c2598251141e095455f839711c6105412081a9034a11145d8816500960d840418a19005e0174505825b13660f2a041c6f7011a) (q (ReplayFast.packedGroup 6 0x4dc69b829c809b03fc026407589ce01d2254ca1313e212a20edc32103b600ea198ce2106611616710866a8aff387c19844d39c3e134a2bdce1f154d15a67008e0c8acf37fc41c43599a6e0d6219bce27066d0e3e71387c486ef0e3c1bb437586ea0dda265c4cb06ed15461c787fe8a970dd43ff4325864a26422a4ccd113210e861d0821c8a471f0c50b42158a46284a09dc2150275149655a8524868b0d14506447188e200da25fc431097d11b62368a18842b043410a4545821a30943cb8215141e3424527815c8a871e5467b4541943222ac409858318da30ca21bc437143114fe1d386f48a7b28644e1881b105114ee0238bb28a4715d43bc80650a46283229ccb450de90ad614b837f056a119a110c2210bc9065662e8a0f17260c8461281db18ca2e94231819480231404008452b942610741f783a90b151496422877080eb13fc03a44e189c2247a086c10d007509ee13d847504b5148e20e8a6c8397139c0e5451f957e0faa26cca13022e136228cc8dd1669068e0d1833597262e942f08334832b06544fa82388a2b13f450b45098a12266a1dcce0b0abe0ee2289c4a507c209ba1dcce271b7625cc1dc450f935e255c38e450b939a23744d988170999101650c881713661012284cacf1341141e50c89b30d290d1e3d88afa80b7016c1a340758bb60bc403a434788620d1c1d5837f182d11de1f084768a0b14dc62d409d98e62e4c5d28325013913de1928c7a81fb11d407e44f183a2074c19344eb94322abc49244e982d60f8a026c1070099137e1bf8353061e2492026c6cf0099124650c849109bd11e612b847889c702cc05883c689bf26f43af44d985c2283a026c62b0f02013204ecc7b013913562bc857513f90fb61f68a0c82d330e44ed868302d1133e1178007113d0f5e67f872307ad132650886df12210d16608832518ba04ec1a244c3919624fa25fc43b08722c8a25cc8e3094512ce6078c5d174a0cd2221ca0d03961834221411f8b5a251408f447197262e942318470895715d43ad8c7c873f0e7c599448d98ee284a21eca1104a205f4459440794260944203411f928216b202dca17087a016c08f420b8416284223dc05b0166286a151c5770eca289211ccc5d181e08e46328a0d02ba0e04151405f8902017a051c47b01450a8e5e3833f18ba12345e38723054512a636f8596894f35f41d244a1873a2b021cac0251421038e2ed86a901c505ee50886df141e28443ba817a806300c41ca44978082323224ac7b915f9124e5078a110f0218ac22484ff02d111de23b82468917151c25a447d860a33da23dc37f18ad11de3dc80be88eb283c35d8cb088df26ac642420b8dc6082a236c9ab154500de5c9803688c72e4c24542a9941e157416582a8827304e450c444598ba27cc4e4813909290f4e62e803b18ca308c5078a0d182207741e94139827229ac576443798b2096a01bcba50bc200da1dacaed07350ae662e897f06e6369c6d489f31b3621fc3ea82b91b0d03e607c8b4f0942208c45742b983620ae21d0ce2714262b2408783b483470e840d144258412091a203ca130166087a202c3db09ed0fde4f289eb1449068e61181a3141d0ed66fd83b487eb23743b940bd942214346398c5d172602f45ff43b99bf60ee20d1c1a30d962ffa1ebcc5d1846283c67f86cb05f50e863918bfe84e338041d0413b87a60f5c138813b02b90fbe509822f04390f5e0d283d398e231ec5088bc70f9a123201dc32100750f0e4dc86cf139e06ea1dfc32f0c99076e0ed8238877b387c33542f786ce0d7a0edca4f03b504360868a4f05ed0eee197864c872337fc1c843b9963e2cc41dac811180e0cdc70f864d0ca60cba1d2c38b1b620e921cdcdaf07350ece595881e87432cac7094397960e207a1c8cb071c250de66d08db486ef367c40143739b3e36d219cc3390fc50d8e19c87d28017002c3e943498fa21f4a19bce5110550cc672887c8865f394436b427b84f62842041c08314310b5e1cb8ad48047008c50b41c18c1a0b5a0aec32502b9063e0c781c081f303d407c41ab8356285a192c23906610bde1b98c4085eb132c3ff42ed91c60ffa04cc95f0809025604c809485d7286440e892485c7001c26342e194320b840728a1685c3285c29a8a0c809b1c542a24029809a00a216bc62307a50a8e36086c505450b2e2f9813505950b565db85f117690b2e35786b4851f236c51d4023851e008a163c30b061e2ada15ccd370c6d0ace6968c8a8273322409c8c8685472e6c0b3427b8e2e0b520e6c1cd03d109be4e68bae811b09bc04642719a120692108c2111b0d06a663981a91421093e00384c68467338c1bb41ab8bfe06aa019cd35006506a666881a8844b3344684420588722352019c359006500be665802e839f330471385ea837f327c0038c9c837b237421b883e837717bc15b89a680e7036c03941b1942231cc28683f68357323434741a998f606962868bc6832b3174246417588ee11bc511416f8d0e364c6cd41598026003c0ce415186a236ea0a2cbeb0ef504661ce8ac08217237c48140dd94261b5439940d7917e15a2062cd370ccd030e12a8777043502fe4e78492817b178419a409f91d2295a041c8b9164d01962128a1280831a3c50b403b8472019460840398dfe323c665403598460e42019c3791a823522017ccff13ed) (ReplayFast.packedGroup 6 0x17845d28a110a1a31cc2af8dfb1b262e4c14e8cb71b360de41c688110a4620cc2b68c070af6134c32681cf1c3a27842538d2d0ed6256c229819883eb283c0a581b90d7a095462941b99366198432f866518fa2a0a0d7c01d034228644d981a791ba13bc2bb88ab150e283c5c08a3f03ee128c1818c7d0956090411182550d7a257432d8946834328440748a0d045e2e545e980a191c6007450c88ab141a285c50785770902115422689b3056e2d0c050802704fa14cc46d81b3035e28840f280e107a2240c49d884b15de16b4001832b0aca023c4a584b482f32c6c4b28da71b5227cc419887f0faa148a074ca11090205e40d082e113fa094462681a701d218443b3801d0aee28644558c7d150e212c0dc83ad0ed506e620088dd174106860bc801d02f7283c30887670aee286445589c318fa22a42828a87109605ec47183b1094616b44fd895912a6198c310860f0b861c9c2e9417b943215dc4558a870ece31f442589c30a6e283c40e85c70d4a188430786ef141e1884455857709c21d9c45483ff147e10ec0fb885f053e17042df844882f3283400e8a19115614dc4e18bd3103a02820bbcb130972246a0a9cc070af5019e273833c803b285c50c8279049e0814507851b142e09e450c8067040a308c507824f13ce27b44c98995131e26044c382b306d2131c0df8d7d06160dfc421868f1b762e4c5068c11083a13f40ee8e0b02ee0e7422887791bf62e942f0801d143214dc0a98709098202845f68b04803b31741a282c303da18ac0bc800b026e068c00e8c7082f3283c50c83690a221ca432b8655115e230c58081b90f521e0c585892f0fb213fc0d0817882ef285c0338279141a13f450c8205141e264c4c78981130e0acc1b4837f0616289c51e83ff02f610d4215802701421b4c0c1848111b6292426e853305ba024c0bb84f516ce07d411d825b0b42000c61888668017157c6fd8d931726308c0ed85e1064a002c675839303e60d6464684cb163e20443aa8d41197e32dc6cd83791662301c2bd838f0c9a073c70e89e116360d6c33987b10e7d0b0e5c98a19040a308c0ed85e1174a0c940058ceb072607cc62e855f141e35f43478d93142231cc05e850d003a0a741ac8233196e132c6cd8b1f06f220445988c070af60e3c32681cf1c3a27844b288331a82148a13cca1705660d84263830b1426062c05880b30b2a0b7413c8439081611e42cd4279942e131c159827917260c841858a13174a178408682bb067602c4059859500ce263c1b481bf1afa0dfc4218dbb1b26283c61186ff08c615246758393021e0b0c6078d2d100a0d3c01984cb05c6165422242e3860a157c0628cf70702366c4198e0b06f20d6c2b6880919f220442bd838f0c9a073c70e89e10ab237ea15eca190a6e1d9c2e542799426043c506400b8016076e0ed831480cf0f640338a17040a2862121c2bd0a39019e1ec8575141e019c3ad8649142e0b8c3bc871882172cc44bf837313e627246cd81670b2d019e5c9832100760cec608806706162e942f0832506c60f6450b82e3193a33ac1c98a0f0216308c0ee813b03e631741ce855f1bf60e9c70582b3117e35f450c837f0d1e36ec6c981bd056e26cc2288a1118e602f400e850d06b20a746468375196e2c7c6cd881106f22cc4603857b071e19340e78e1d13c225944198d410a45042e1ce82b3117e28641718a0f0aea1d6438883f10a6e23f44e186d118da212c3d486f30215019e1ec8a0f08fa283451e8a17144e0acc45f836506c228641bf84c705c610741858575037a237415b89b3142212040c187790b7a090c4c684090bda278c0b584350856009c05085ad171a137404985330b42096c00184ff0bee09e4033447d8eb215d436a89290ef21d421ecca1307b2285c27184c687b3284c50b84c7016202cc2ca8579056622fc6be868f1846118c5c98ba50bc20434190833b141e0f6437f854906c6327c67583930abe36ec6c988dd172a303c40281f3088a0c141ac8c8d099635041c08cbf1c1632dc6cd837916620edc40882c306b633e42bd838f0c9a073c70e89e11bf610545fc42c385861002222ca19150e18442ce884b174210021ecca0d0fba2e4219ec5db0b71069611281a507b20cf21adcd93163625944f989c91066059c23e41ad941e27cc16583c9035a1a62071c4e701c5017e508818300bd0bee464863a82ff35046c98d2d142214346398bc706b605fa017c97f06e6369c6d489f31b3621fc3ea802f196d007600e801f0bea0bec2c387a482ff364c58d8965088a05fa260c4bd1a02130219cc4db18f10b566398a110a1a0ce2159c30b153101066398a111726010416a8c6d0cb222e415943dd9432270c59083dc8a43160427044fb8bb613ec54a41718c221d9c48386751096139c0b8448b8a42283a108c5d90915031606282108a9715dc33843758a962ea41ba45cb86fe286418582b71532210c45f85c7879630722e2c5db0d390c7e65b831f13ed170e3198a8d0d8d088612a82208703285c59e431f870231cc508810d03520c7c64f82e1184516ce12a88868b6309543bc821a8b3b1d9c63e4155941a27ec0aa825a85f70bec50c459b891a16922cbc29d196d164e70e85848b132a1c1bf85888b170414083837f086e16261b4835c8b0f32f450c42fb8f5e21e4510413b98ba04ec11c429d85f6)))) (q (q (ReplayFast.packedGroup 6 0x30445f38d4118e6284428685e1174a0c84086833b064a13dc41e8041141a283c62e833507ae17fc6be84971432308c50b868f1b2602f415c8cbf196e366c0a3406d9b763504508850d0bc22e945c98321021a0cec608832518e613dc41e8041141a317419a83d70bfe0aec1c98127141e2f9c50b868f1b2628646be849706ee01b46fd811b193a02f415c8cbf166232dc1db8d9b01ae0372036cd931a82284428685e1174a2e4c190810d067630441928c7309ee20f40208a0d18ba0cd41eb85ff05760e4c0938a170d1e2f9c5078d7d092e0ddc50c8dbb0abe308c00e8b1f025e36ec58f8a1706fe2844506841d003a364c0be822f00da29bc00384030242382c1ab8227086a20441b2824b066e1084049864c825f327415c8b31072e0cdc04e40dd942e007416b81ea81af308c5078c1102f2283204ec41d003a1934197857b180e382c536409392fe04f2021c025142d01065078041141a284400e819d122e236c50b841d05d6010c50c881d0a6e26e4455875f09b205f42bb837f07de100c0a9834b06a20b4460281d70b6e176c52540419422283c50c80930236284c06e85750caa195c557804115c60c4c3f68af88083364c6a08a110a1a17845d28b930642043419d8c11064a31cc27b883d141a283c049811b193a02742ff82bb0726049c50b868f1afa06ac1bb8a1901ba284c32a8657155e1d642ba8537137236ec6118d2d01ae27dc65b8d9b06e62cc41db8215163625944f989c9198e20cc0b380408237009450b40939afa36ec2f08ba517260c84086833b18220c9415d8a110a1a31cc27b883d0726049c506841d142e1a3c6a0801d1b2637ec2af811b143214dc4dc8d7d142e0dfc6dd8a11141a1074608817d045e29bc09084031c1610d411f8d2d09be24943d88007061e08ac1ae8093058a0a443f0812e8237284c64e80dd093a195c04e8a6d09d617fc0d58e0b1a5a0ddc4fb8b1f196e20446cd833706e6046a11fc55f1bf617845d28b930642043419d8325057628442868c7309ee20f41c98127142e1a3c6a0801d1b262f8c6468377163e204419b864d065e15ec6038b3112fe0dcc4f989c91b36059c18f41af9c1610fc6fd419d833a20bc0d7423b803a284c06e86550cae286446e8aaf055d035e20e89510086236c06b4215803a284c36a821503d7382c0c141cf955e2ab20d9c02514221b7c003837f05360d4a085c577136622ac54381770ed231f2062cc0f1846283c2f08ba51726031465b8d2d053a0fb462e406d942205f4506852b1c1608bc6088dbb18e6327c6c9806d02160e8418d8b311b4e25fa036ca1102fa28342958e0b07de02cc117841d182236ec6398c9f1b26042c5c883a1055a2cc406a806d12fe2b4c6d389c9063a313a0c6c9e10319013e203839f009d06be4f88a1c835b2f0455084f081d30e4407441a7915614820d2c57b0afe0efa074c55f01d1068626a8c7c82372cc408d416399f2209419b8163057d046e08d864c8013272c004419d8aee27c43ac86d505562872074c3b301d1063670e83bd065d060e67c8825066e19340b1c32f0abe15ea0a9c81d115614dc52482eb059e0c1c1a58b78827b2cc408dc153065d042e6be841d080610d4090837f0d1e29bc7058dbb0bc22e9400e8d9317262a641a9836106ca02cc05881eb033a37ec2af8b1f10220cdc326832f0af6042c60340e9866e15ec1dd409386fe2a640eb8cc304b101962b483310c9a0cbc2c2855f1c39007600e839d082a1002013c415073a100200eca19004e062c509801d040a285a00ec01d004e062c5098583030628440c28a0f0eea0194506841d08ae100203bc1ab191a06945f18c5d0e1a34b2013ca19004e285c21c807715c200744558577150e29dc0138a17040a10e450983ff075a0b0403b801d0aee31f43b5845280ef009c5068535142d009e50c830b004e03a4507801d05ce009c0748a13003a15dc507862b0f0222ac50b8a87139e23744d98077075a0ebc1d384510126023c2e284a31616257c46140e9804e007421180e8822f32dc3ca8cbe81d303a43ee8a0c81d328345c8401b88ea331c00d81ac814323744d984ef115615dc5438a0f09da256c09e87a70a5e0cb40cc85b50cb6046a049ca0f003a22ac2bb8a8706fe1dac193845312da2bfa03bc9b3034d00c64f8857d013603ec2968076804f28640748a13004e00c40728a168063009c5068535142d009e0748a0f0a36286450b8a0d003a284424080e9141e0adc1bf89b3022e22ac20e81210806100421a802708aa113405088db01261374526823f047628840d9834103ce15940b18b8d16ce00c20a3c7930ada27cc4e4883302ce148a074ca19142203a40a38a0d003a22ac2bb8a8714221da463e8a771626285a0a3c25106e2133c50b40e99b262e4c19085e1174a043419d818d05aa28442868c7301d231744a7883d072600dc67f81f31afa285c3478c23141e068437f801d0aee28644558a87035e238c4d984ef03ea303c0a38359191a132c1d38e0b075e0eb4127843b15c2350453b81cf0956327a127cd9317260c842f08ba5021a0cec0c682d51422143463980e918ba253c41e8393006e33fc0f98d7d142e1a3c6118a0f03421bfc00e8577143222ac54381af11c626cc27781f5181e051c1ac8c8d09960e9c70583af075a35040e7849b193d073e277801d0aee) (q (ReplayFast.packedGroup 6 0x17845d28b930642043419d803d181e0c9464f8ceb0016283c37f8c23100a06ac15d8393024e285c34785ff06ee37ec00e8a190082084c1828cbf196e366c1b9838d1426157c6dd8b31072e010a020cdfb1b2635046be85e1174a2e4c190810d067600f46078325193e33ac0058a0f0dfe308c40281ab05760e4c0938a170d1e17fc1bb8a19003a23742af8a1118e6143432c80c51b360dcc1c6804d00b227ac4f280410aee28644558a871366237429e8767034e22a40b886d90bbe17744a983e91449010662e8523106615b41cb83370c9a0cbc2bd83910736035c2f98135008101660268d931a8235f42f08ba517260c84086833b007a303c1928c9f19d6002c50786ff184620140d582bb0726049c50b868f0bfe0ddc6fd8c731422143432c80c51b360dcc1c68a190abe0074018863918ba148c419856d072e0cdc326832f0af6301c1c887bf068e035a026cd931a8235f42f08ba517260c84086833b007a303c1928c9f19d6002c50786ff184620140d582bb0726049c50b868f0bfe0ddc6fd8c731422143432c80c51b360dcc1c68a130abe36ec5988397008736ec50b801d1b260cdc326832f0af6301c1c88e0b12ca2cf4218883307520ad467b403d942e00f421c841d080500f601e88dd143226cc50b801d0016283c28d80070ef219240a580a3157e1af41f5839509dd01063d881e1054500c650c88dd006100f601e8a191366002c507851b045e237450b8289073e059413382550082002c507851b023600f2020ca11139e03dc315892f089224ec47c88f311ee13fc2808059155e0524510403d943226cc0058a0f11ba13bc01e857711562a1c0dc89fb008218ac245843b17a50106507800b11ba28644d984ef0aee22ac543851b142205f40fa403d803a237450c89b3001613bc507851b045e157c50b837f029600f44e780f70c561e040f6844909fe140444d8b0b039e2abc12380bf0a6605cc3d482990ee2052443f81d103a60ca201ecd930016283c37f8b93174a178408683210676308c23185490576327c6758393024e35f46a08a19142e1a3c03b84cb1bf636ec58f801d0a3608bc50881a902fa10a429585791c1607d4408810501fe2a1c2ae88b912fe34b459889f7180e32dc2bf8d9b0c9a2c6c0c640318a7a069c64c400b942e2834005843917a500be1c6801b980e0e5c0d2400b805e284c507801b003a28640f689cf0dbe27fc4108a0d083a29b40058165141e22bc46e86df0c56273c27c892f11f22e12005ca17005e284c00e8a190036283c11d8423141a10743c086df01f229b4705857503da273c4ff8821115e11fc6c98d410bc22e945c98321021a0cec6088325193a33ac5f383450bfe0aec1c981270d1e35f40d583771b7627b44f389b311ba157c6118dfb00162c7c182881118720cdc1658a47013900be5068a1917a62e540188123078a285c50c8a0d0062157c6388a0f003a006c4e788dd029629bc08a8e0b1afa308c2f08ba517260c84086833b18220c9415d868f1a82364c6fd89b3005e33ac1c98127007a283c00d862b139e283450b88dd02962864537892f12762f4c018812311b604541bf87810d9e245c13d829b0402090c1ae403d98ba0f4c0d185ff035632fc1bb8cb71b360dcc1c68811066e1934197857b180e1e4c2b68139139220cc58885228063283450b801d11ba283c0a5801b143229bc05f82990c56273c4978e0b045e35f43c085e1174a2e4c190810d067630441928be7083a0aec6a08d930a1a046c6fd855f136624ec49e8031141e18ac4e788dd029602fc14c87810d9e01341e1829b195e1d040d6403198ba057441e8393024e00f40188a0d15da15740f180db00e203f2018c65d005e0d140d5897f071a204419b809d166236ec2bb800913ca225c018403d936623740de82c7035900c650f8458805f327c0df851e8037283c020801d11ba01b450c88ab103a010c50989f113661ff437386e9099a272c6c98d7d142e1a3c6a08c11174a2e4c2f08c7309ee283462e833507ae327405e8cbf196e366c6118a110a1a0c84086833b064a20f42ff8497022e0aec1c9812706ee024c1db8c2f06fe1de4017841d02b2037406b80310136143c43d82fd0906023448e892100021e945ed8523007a20cc098801b0735035e6118a0f1a8234b467b83a51066007c4dd83b4808700bc0218a10805f2e4c6c98d41142e1a3c5d285e11822308c6398a110a1a010462e84f7141a0cd41eb8d7d0642043419d8325107a17fc24b811705760e4c0938377003a157c6fd838d025e364c6a08a110a1a17845d28b930642043419d8c11064a31cc27b883d0082283462e833507ae17fc15d8393024e285c3478d7d092e0ddc6fd8c23022e0e342af801d027a285c5068bd3086a0074507806d02960024090822f142205f45c98c1117ce3504639850d0bc22e94190810d06760c9427b883d0082317419a83d70bfe35f424b8a1913662074455857711ba308c3478d930126327c0df877913e21ff426686e70dd21cec397822710de092c06b8a0f142e1a3c6a08d9312fe00bc2108d2d04da1d3415440d781ae1ec404d850f0a5e1d340f0808d090a096c3b684ba827b02741cb8336825f32740498397066e027208bc97f06e627cc4e48d9b02ce045a06bcd411a5a27dc65b8d9b0f2615b44f989c91066059c2a140939726) (ReplayFast.packedGroup 6 0x42c506406b997e08cc3474039984600e4507403b814e284c1708a0f0ef2035c068803b0612107436a8a57013e10042c7806b16a202e2068c0a71426034450c86d50321035e0538a1305c2283c50686490eae035c0538a1305c2283c3bc85bb14ad035e0538a1301a2286436a819081a30c2c01d40c593de0bea01dc03b1406285a01dca171432029c50982e1141e1b544f8803b0e1e0eb41d781fa80ab32fc3478cb680a70d0c194805500a6031a05fc22d18a9029e50b89c1014e285c50c8851139e1b3c4ff40a7942e27040538a190daa06445b040bd81d206bc0c140a7942202bc11884288147029c055811c814327dc00dcd7d191a006c50c406d9afa286441a8379166220245b7818280370dd465b806d00361a1c4bb4039941a303c01c409d830a1cf40cf4093942207f41058a3680db364c119837700362cc41b98d7d1971006e58f801a805f0dcc017405b97e605bc1bc403d88720bb4542403b903a2d4a013ca0f0076009c50c88ab0016204c4dc85a30a6e0f2c0058813115614dc2bb84a500b628340d389fb0a962c6428989630c42182c37789e513d6047c32240278016286401d88131156283c2bb8a17004e062c005814b00e201b401e4027941a009c0bd403d943214dc0058b9114de238c1ee403b80160e246968b93007600c450c8b370d9e0c8440b89cd0b522f740b68c2303b601a4675834f0a1628442318c730dde32240c289b910c223746dd86871afa283c5d285e10ade1e940d4803305ea285c347803d00162f4c03883ef097e09542bc8744807b28346078659018a2fcc59883b7007a382c0c18b1b008620d2018ca0f013a285c0498030813b002c50786d31a0500c650c809d141a002c46e803103ee2c8420f88c2813b0e9c21883fe812728644e1818b0a6e002c0878b9117a616c45e788e3097e15d43de83db06fe051203bc6150f7901c611783f906e100be3c9802e80db09543de4029942203b41f2802880b72f4c537800b115623741378185070e26e44e68577119614dc50b8535097e283c274821104b61ef45b48c6c80b3157c00d404f873a2cca00eca19001616b400e404189c608140cb401d9132007201ecdbb001628641c4855f0d0e35f421f8dfb072e0cdc326832f0af60e4458d8cf7106900c650c89c3057900761ed8524801700740058a17143203941018a0f0062009450882e7036500c600e8a17001628640728203000e12ac4d988dd09de028c24f8a7708762b8200eca17006225cc00e800b1432010450b89cf142600c421c89b311ba00f42bb88ab07c62a1c20181771626106463e824102e6095c12a801d11ba26cc00584ef115604042a5827d0aee31f412085db139e0f8c37181850fce07b450b837f112e28cc27d82870e0629fc361840c807b007446e8a191366002c2778d931a8235f42f08ba517260c84086833b007a303c1928c9f19d60104109823903560aec1c98127142e1a3c2ff837718ba284c01884390dda008c0fc83fd162607dc02c83b912fe0dcc2ae8d9b009e016c50b837f008200c401e88dd001601d407984b105320a5c148814d017e099c34882410bc9016e65b8c71184a0a7202cc05b142d013e0be8769034101060188a1914262844020804d81a2013a020ca1102fa10f450b84390dda002c01182490ed21354589826318fa29da018c01d143226cc46e800b142e283c02084150062273c315878100b215dc45587e707c62a1c4f589e5087e05ac02689fb04b6212c58581c10c1a19144b386fb0e3e28b451288c50ba101666c98d411afa17845d28b930642043419d803d181e0c9464f8ceb0016283c37f8c23100a06ac50b868f003a28640188213060a32fc65b8d9b06e61e0431589cf0082105415d8393024e17fc1bb8dbb16620b5c1db8e0b03062c6c6d38da910fe01344618b0a809b283c27f88c3089100c60208d931a8235f42f08ba517260c84086833b007a303c1928c9f19d6002c50786ff184620140d582bb0726049c50b868f0bfe0ddc00e8a19136623745088c730a1a19640628d9b06e6010c419804d0ada15dc45583b7150e00c44f589e5087e382c0c1839b1b4e36a42f98135113a21e402c8a19103a15dc20a800b142e0bac3b38bcd0a0a1674025887c80b3317406b84ed12b60a8c1968443046a24d414a84690cb60552018cd931a8235f42f08ba517260c84086833b007a303c1928c9f19d6002c50786ff184620140d58a170d1e31cc50886590a1a03146cd837305760e4c09385ff06ee286402188330ada0edc00e804d103a01044d988dd006218e428b846f18ba272c21f8e0b02c60e6c06b813512b60a8c49a84690d7218342ae404d9afa364c5d2800b007a303c64f8a1918e628442868a0f0dfe2e4c61185e10cb2010c4198d410642043419d832519d620140d58a170d1e03146cd837300820aec1c981270bfe0ddc00e8dbb16620b5c1db8e0b12ca060a021ca0f0dfe308c2f08d41172633dc29185af18b901066c98d411afa17845d28b930642043419d803d181e0c9464f8ceb0016283c37f8c23100a06ac15d8393024e285c34785ff06ee286400e88dd0abe37ec020821303da03dc3158781060a32fc65b8d9b06e60e3402185770fce028467b88330ada0e5c19b864d065e15ec60383911c160e6c218829706fe225c0168887198d010e6c98d411afa))) (q (q (ReplayFast.packedGroup 6 0x317c43781768083002c50a82ff11960d4a01cca17007209741e34039942e00e450c81ed0062002c04880410a9e27340c5846b048e18a433784e30185010650b8a19008100e65088251142e10e402f4031861600e4018804f074e10bc1ff404f807200c406680cb018202ec50c803d0316013c0f8842d14aa0ffc1d6876b0436081450b404f809e00f40058a0f142e02dc1c1843514220ffc5f68bd313ae153c31588e3075a0ebc5068b250ed607dc2d6882d06a500e650b840f0856100a018c03d0062285c01c807b011208a45968b670ea502260c5822704962d9c3a980a680f702640058a1113ae022450789110072285c018803d0316238c1d380bf16ce01ec2ba80f909121b6c3978abb0a22052c05c40bf86aa0d7c06b837b165a087204cc0890072285c01888e1142e283c5c0800b1422275c488803d03162d9c27e8abb00f500e60448a170062002c01e818b008e02cc0588595041a026411180bf06ca0d840e28038817f00f450b80b3016216541068a98814f288c2d2845e813308a45968b6706f902260188a19007a02241d683af0ed602fc1148b2d16ce2902044ca19006200f40c58a170666102c24685a516ce0dec1ae820d06bd00c650c803d031600c404c803d0016286440b89b301120e741d683af0ed6317c2d180a7142d026605f82dc806300c4508845d01ce034c067800b007a062c507862b0f0200e41178a0d04160fec0628a19006200f401c8a1713660e741d683af0ed6317c04c40c59702116c2248175022611da05fc03d03160eb41d7876b043a081450b40a7845e28341208177006a131a044c18b05b900e65088a0f0f02285c00589d7143200f40c588dd102e132410e80b30af202c43de8595170208342c580388063007422e8a19007a062c005847303ce26cc22d88dd102e0e741d683af0ed6317c2d18031141e285c04c821d036a03e40708b831742022204cca190016205c2d18861048208bc5068099141a00d42634099886e02142da40318062065a044c00b09fa100c25f8c3312fa027a042ca3f15c2238c25f408181fe03da01cc00b007213f4590403989fa027a01ac10101a100ce21883aa805f061c5b28a17030e00d40578231044e1fc450c802f0f6226cc1bf8a0306ae0db41878bd106d621ec044823714221bac1298025141e00e43248032807326cc11b8a11014e061c1188a0d01aa06dc0908b8c806b286401788dd103a108c53e88a714221cec39b887b142e1bac01280c50067256c3668a76805f285c6968081014e31745d28085050a28642858b61084601a4508850d18e61bac01a894f107a0d3c4f88013001e031446e85591bf6213c1298187015e02fc31c8d930abe35f434780c7083a103c20c8039084233fc32e8d41006627dc65b8d9b005e382c2188098818f34b404080a718ba2e9404282851432142c5b0842300d228442868c730dd600d44a7883d069e26cc06288dd103a004c0078a7d141e15642778dfb0e6e1cec3668d930abe35f40638a6d0b86127c705855d0cba35045f18c8d005e366c65b89f719fe00e410c88ab02ad031e21d84028133003c0098e0b0f7e2d14075809918dd0316506841d07e501be06a88e9018d00f628a803d141e284c07c830b00de031420e8a19056e237400589cd007a285c507858b013e2c8446140c5807a283c28d8a0c80df28644d988dd142615d400589cd007a283c4f880c501ee06ec425809f0dd22bf459087b912ce344c457821714ca177c2cf846d00dd02e6005884b15fa1ee44578a0d0eb602e207ec8b9086d03de50c800b102622ac076c105020e10da06ec0fd013d035e0058a1113ae1224488857501f2232c07e80111096217c24a8b14807b284c50c8205142d00c61028a16804f03e404f401d942e00f400e8a13004e043c5e7402781ba00f400e8a130316002c01380310aee009a018c03109aa340a013c03d003a284c50c802701ae00c2013ca190a6e28343b3803d003a284c00588ab102631b401384a11386168c0bb40dd941e14d450780d7143100762ba8a19007a081401380dd083a13f450c89c301ee127429b875901da002c07c83f10c26230c1e68b2110c2007206eca19040a009c06e40f7941e081450c40ed807a03dc0768a13021e2f3a076c57501da03dc29a8a0f14321d64298841d1386127450c810701fe041400585d9003a085c1e640fd80161de426140ed81ee14d40138a13141e03e407b803d0a6a283c27e841d001603b430988c3164103e60058575161103b607c837f01d903e650c89c300160e2407b803d0a6a009c5098759141e13f429b841d153e22ac40988a90dc227a44f78541145231b40f784bd040e218c31083070d5e0bc430787250922259c1ee88ef04d103de50c80d7004e0372076ca19138600f4005825b07b621843d78319079d037606b8a0d0a36283a06bca0d0ece00f400585e3087208142018bed14260ffc308818109c60104471818b043628445d0825513ae0b642a7884b14b2139c2ce815f0c29034608181ca81732834005809f15fa1a943dc8424813f149c005406792e61cc404f403d8016273450c8817137200f43ac86d5099a238c1028a27141e009c394403d943214dc0058817139a284c0138439007a002c4e688dd098900f6508817d12e600f439884d517da1bc437786f3141a019c2b78b0c813f) (ReplayFast.packedGroup 6 0x2862000c00113e200140158019142e00841b38951007601e4000800513e20fd4508856511ba08f4022841d0006023c0c288ff136e02444d289d903b201cc029402b969e286200cc0010072283c0048021047a27c43bc858d000a000c0ea88dd143a0fd450c857d0432229c5a785a908de142c09f81250a0e061437382f90a5e15542428b5b083a190c2e4809b0a1e0bf4046891d1242220434c84010d5e156c1e081e08003285c001808f00720064095800104c2063c1d780ef0056112c36f898d089e28446158a3d082223b412382990f722d5a015c001004200ec149827d1432001401088ab00f9000600c8021005602a405688e9000604ac01c8a0f000222bc0c2800d005a00e4507800d008e000c0958001115e109c010858d011e112c2478b590b4e085a016c595012e12a4508402b80420c2c1bf82f68033008400c83ad075e07ea00cc039141e00343bc86311251001640e8a18800700e4507804f0dce000c44884170825000e010804f0daa08f40018a9d04fa036c0c286df1422078c2a989b701e2099450c86e90072283c3bc858d043201f4447888d082e28cc2e8848f0386056c0e4878280072864010803d009e1ba43738039141e1de42c689f10006001403c88a70a5e26cc10c857d10f616ac31c830115ca24742e2849f00de09ca001c03d009e1b7c50886d50042286402c8039141e285c0c287790b1a27c402988a70006286411e801904c6021c0f28bf114d2022c03180e1136e08642838343014a03242ea88dd09fe187a001c249136600e45078a1706fe008401f8003009e1b9c374852f1432229c11e821910f61074037802d01f600ac569402d941e00b421d804900561e8c24f4049825a2f24024406f81c2037c3c640538dbe284436a8561143208f40c288d9083a0d9c02288db12a20b242b5806314d2022c4db80d500a609741228c2f16b1014e36a81850dbe284453480d50ac20dfc11e86e9091e070c00089a5048a23a44ec8a3514420b4c02940598042013c36a823d0dbe284437486e7030a00e45078a170ef216344658311082e1744247841d06ce0114000856b010e29a4064806e809f013c40e8a18809f00f402789f115a226744d98a18809f27c4284403d807a108c50c403d804228442b0830b142e10741b388e1015a16542004039942e14d2010ca170a6a00845e94023801a00f2010c0210016283c50b843111ba273425f858301f20372010ca170862283c00588dd097e002c50989cd11ba08bc02785771196000410882670b66027a00fcdfb1c16016200bc817001620741878a03142d00560108b61002a27c400f800f002e062200fc00d002a00841188b6113e201ec6268a11139e30dc4fa8a0d0d8a008c1d18acb003e02642c880a3013a06140b980390282050c1ff8bed00fe294450c82a114ed02764ff8a1881331d744ff8a1880f700540108b6113e2283c37f8a0d00f6107404e81df140e0a9c53784471422095421d89cf0c5605a420d407b941a008420e83f3002a011c2cc4023804230dc055836f0282087a010c02300422834126800b00f6022650c89b310c1008e0108a0d0dfe283c131802302cd008601088e31721008600a89f5142e00840be807104aa283c4ed822f187230dc0b0800b003e2734537809f04c60f240448743016a10a2044c5d90016285c507894d06fe0174342840c804329bc508800b13ae27d4507862b142e052c4ed8c39186e05845048a7116220ba450c840507b6205c4d9853314422dd4147401594320054005800d15e9005650b83670112283c37f8a0d083a08bc1c280450516286461c8c37002a00844b7868111ba26cc42887eb10f500560448a0f0dfe28341178385008a286458888dd13660052004c9690011024e0a082228123209c2ab4089943202444fa8a0d0112285a048c00b001a2bd2044c00d0dd628444e780af01ca246c3ae88e3157e266a03dc817143101de46584ff0a9e175a02fcd410bfd011e4f8805f13e21344023405f80be284c5e9843b0016237453780011642013a02fca0f0a6a285a027c00b139a23742bb88cb0422027c50b84ff0f7a024c12a817d00e1011e4f88a13143226cc50889cf1722238c1d683e3015e0272020c4c319f500e612a8777148900c668282f1142d00ae2728300804f07dc25f8ae0802b30f41e8841f051500360068a171381003650c80270072009c2bc800b008e0034507818b002a1ef463e82550482088a00ac02b004e02cc05885950016273446e800d142e283c00a80310212027a01cc10f141900c6425825b097e183445889970bf500ae0068a17141e0adc4d9800b0bb2151c2998865105a2dd415940278016003450b8a0f004e17642a3882d098d009e00589cd11ba003450b8a0f004e00c40058091001a283c0c5803901f22f3c0158647096e01da01cc00d141e002c4e688dd142e212c00a809f097e18345d08402804f283429f814b179e2c84013402b941e08843664015942e0e9c015839914ed004e2b8852d001620643d888b908c22524294400d8062002c0068091143100360068a1104a2285c21c805e801b00e4058825f002a004c006800b139a062c2a780c3009e285c21c804117a62832027c46b048e18a433781930c7e1102020c03901620c5c0c580c30ae6010408880390162114c08c8573062e00c413a8a191366)) (q (ReplayFast.packedGroup 6 0x256c3f28ae712ba0a0c2b18128803f34b400f800d1afa002c50c8d41003a0014508850d00be009464f8bc700122ffc0198c73181e28340218835005e01a441e81ab00aa000c2ff8c5d06920e4c0938a170d1e1a1c2a883b7184600542f08b931a5a0e2c1cd80211076285a010cdfb01d1007e1c58e0b0736060a00cc00d1846303c506800b1432285c3478817011235040128c9f13661a1c6be8015003a0014508850d18e6178462e88dd1726212c12d860d08d234b41c5839b01790046006800b1432350400e802f000a01a402f8a110a1a20f40128c9f178e17fc62e83490726049c50b868f0d0e35f40d5855100122ffc0198055076e2e4c0ee88170112005463985e10abe02040298dbb1a5a008c14083b304e200b403285931c16159c6fd82d6801f003400e802f00d2017c508850d107a002c50c8d411afa009464f8bc7035600cc02a85ff18ba0d241c98127142e1a3c343855102fa157c028822f0a562cc47058809074100260028a1118e6178400e8c5d00162e4c2598047006d00162f088dd003a002c5c9854f000a285c0048a13193e00540078ba5002200ac05880b3003e1e042e28019143200c440b89b3141a303c0448589060a096c61184bf0041006600280110056002c2a7801f0f02285c0048a13001e171405980b1193e007462e802f0bc22e4c5d2810d115a33ac00c8d411b76017c46e8a191afa205c4d98089051a2f1c2ff8cbf035600cc02d8031141a1624425825b0c1a11a45d08cf7006a2d142004035801a382c0364031801a002c50c8b370dc6205c04481ed003e1e040048a13002202cc058802b142e237429c814b1642216c23b401f801a002c00f8185166e286200fc0050012284c5078a17184a003c5d28015193e002c2f0801d18ba2e4c00f8137181e1074117804700e231c412b847117fe0dfc01a401f800a00245098a0f002202cc0588a1708722ee46fd8d41193e007462e802f0bc22e4c5d2810d115a33ac01e85ff003236ec65f803b00b62c7c1bf8d7d0062007a01aca1714d60cfc1e481ff091a10e41ae804f05e60b7c5b381f901260252018c03300b1007e0028a170872003c00f835c8023001450b800f06fe0d4a007c0091426285c184800f006a00140078011061e002450b800b0a9e29d414d846706460c3450c8089030a1b9437188bf043a00fc02080f515d200c4005893b0c1a02145404031909a0f6c2d680310b9a0362018ca0f0c5600c427f89fb13a61a62020c24113661b8c0048a13142e11ac30a825d00c60ce45078439004100d65068b7307de11ec0358a0e80432ee40bb401f801a100c26b83ff0562007c1f382e48023002412a821e801300340128a18800b00340088255142e0014507843900162a3c02080090042053c1e48263143222ac29a8a0d044601841208034801315dc00588cb00ba2a5400489b314310106006800b030a2cdc50c40118016232c2bb854f00221742010ca17000a283c21c8276802300244d98a188013176c2ec884b142e001450784390016232c41388dd0a6a25cc5f68a0d121200842da40058016232c2bb80050022015a002c00d11ba002c4e6862b142e01045bf80090aee01143c088cb104e153c0f4893312ce20b446380110bba121c1f189a5000a1bf41fb8bd304d60f545064005801a002c41389cd09e61c2c10783f7000901ae005818502fa2442031c241045e28344fd864b0411015e006800b0f6e15dc02287b900ae096c14c88dd139a18ac50b804116fe153c235851905b62f4c0cd8a0d03fa002450b800b04fe0bc44168465090d015e005857700ad010600585771272232c3c0893b0081017e5d2805e80c326cc50b897302ed017e00e8c5d00162e4c2f0854502ba04346078c11129e146c37f8c71044a1e5c0238c22806301d4018405b86ea286202cc055166101162ed804480af232c108405580b62862029c0ff020a03f450c4051800236ea027ca1705de2b5a024ca0d047a035457540478a761cc2016c02d001a15fa01cc0071431008e01c8022808b1e0403b40298052283a01fc0ff01d9004e0098a18807b00740ca403b80d6285a019c055142d00660308126801f0c24185815100a20d340078a1906160c3c01d8b650dbe2ab2007c00b064628640128c9f003a31740178ba51726178408688ad19d6018446e855f001600fc007802b0ab237ec50b868f0066382c00c868f1bf617845d284390a6a100c11c81f31a8203cc2ff805701410066507803d0f021ef400c81f31a82101402f8d2d014100fe474876b004a284a01ecc23141e1e5c09d402d805a193201dc185053500e601d801c805f007462e8321050900b6006832e800f080c50b80e5141e00340128367038e00bc156825d000d0096285800a800f03940038025142213cc4e786df07c212b40b28492800f001c3bc864901ca1b3400682a50a162abc005802d13e2295a016c8dd001a26cc26689c51396142c005800701ca120c3d48afb109624d448a890d09320f7c52b402b8b1e02d45094023942e1a3c6a08d2d142214345e389f7196e31740d8817f19ee1a1c2a640218f6e0732006ca170046140c50c800d142600840008a0d0a36283a010c001141a039450b40199642009c0a58a0c800b0f845a54003906a12ba000c0030002284c006802109a228444e780af18c627fc50c4003903a) (ReplayFast.packedGroup 4 0x142e000c0008a57000a00040018a03015a0ab4509803900060122002c001000602bc52b4001800200140018a1302fa2d92002ca19000a000c50881850dbe2d92002ca11000a273c0044005802e2862000c001142e28340038a188007002c00180111431000e50b8019003a00bc002806900be2844286883d001e2f745e38c5d1572284c00a8003184a283c0c28a7b045e303c0ee81b106b20d241c981f313fa25cc0068dfb002636ec0338a188027382c347855f002500660078bdd003a31740028ab9142600545c98003184a283c0c28a1114f608bc607850d18e6178400c400f8016003c50c4019974a0a72006c0051422000c5078251005210ca001c0031426286400680248027003400d4011801a2bd2007c00d166d002600689fe800700340058a19000a28442868025193e285c40b8089136605f446e800917fe003c5068003162601343b484d5004e31f40cc85ad04b60f6c09982630f16288402588db059a10f41e44003974a003461180051432009464f801d142214340048bff001e303c506802f00d2017c41e800b1a8235f45e381ab006601542ff8c5d06920e4c0938a170d1e1a1c2a888170112005463985e11726010c41a8003076e00444fd80190202038c00f800d141a002c50c8b37102e23743d880830026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000400000000000a000000004000800089024000020040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000400000000000a000000004000800089024000020040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000400000000000a000000004000800089024000020040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 53, 74, 77, 84, 87, 91, 107, 122, 157, 159, 206, 229, 231, 234, 243] 0x804a00000400000000000a000000004000800089024000020040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
