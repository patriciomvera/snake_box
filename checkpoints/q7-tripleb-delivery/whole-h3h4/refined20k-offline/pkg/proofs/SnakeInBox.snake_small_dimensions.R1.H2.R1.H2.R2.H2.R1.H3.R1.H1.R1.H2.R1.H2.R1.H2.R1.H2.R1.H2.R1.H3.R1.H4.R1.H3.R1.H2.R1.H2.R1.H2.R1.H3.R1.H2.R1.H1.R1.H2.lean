import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21642a849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc217c2d84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1722dc5a8b3)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10f1d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3182b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0x18628c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3344684d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe16c2981b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2744d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x87)) (.fork (leaf 0x1da2f45688d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc59833) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842e859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346584d)) (.fork (leaf 0x10c16d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744c895) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee39c6b8c7)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224446889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f636c5d89b)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5563234)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21642a819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x20238460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1b23542c855)) (.fork (leaf 0x1e62d459893) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2cc4a835) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d42a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b23544c859)) (.fork (leaf 0x14622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578ad) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea394628a5)) (.fork (leaf 0x10e195) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744d895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1962ac45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c234466851)) (.fork (leaf 0x1e61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x15a2ac5288d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x110197) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11b806)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1b21842c855) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1101ef)) (.fork (leaf 0x17a2844e81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5588f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x110a1f)) (.fork (leaf 0x1762bc568ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x10f18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239452865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f1a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a228448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c638a7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6565234)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xbe1742d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1762dc59893) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3346584d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15229c52889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2744a893) (leaf 0x118629450))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1da394668c5)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc33857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x720dc1a833)) (.fork (leaf 0x1822c456831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c436831) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4561234)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d42a835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6704e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19231c62889)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e23c4580f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3345688d)) (.fork (leaf 0x1161b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1be2844f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x14624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x114195) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744a88d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1121cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x16625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17a2ec568ab)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2444688b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f470881)) (.fork (leaf 0x17a2b45582d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x13225c4a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21642a819) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e460881)) (.fork (leaf 0x1da2b45582d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422744681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17a2ec5a8b3)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1dc39857) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578ab) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11018f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d459835) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10e18d) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842c851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e861) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0d416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xba16c2681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c698c7)) (.fork (leaf 0xee19c2b837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x16228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394568a5)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f636c6589b)) (.fork (leaf 0x19623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb5d64234)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21e42c855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1f63cc5d8b3)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d452895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762b4558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11a804)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101c7)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x10e1dd)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17e2dc5783f)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x18622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722c454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10f195) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45689d)) (.fork (leaf 0xba1542681d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10e1ed)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b875) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d1cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1622bc568ab)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b432825) (leaf 0x124818))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f47c881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x111197) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb7d68236)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023c460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2744888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x114a27)) (.fork (leaf 0x17a2744a81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d855) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0xee1cc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2cc52835) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c698cb)) (.fork (leaf 0x19224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c43786d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4d897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc578ab) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3943a86d0ce19832c4504a)) (.fork (leaf 0xfa1b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1101b1) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc39863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x10d197) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb6d66234)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1b61742d81b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7)) (.fork (leaf 0x17a2b45288d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346588d)) (.fork (leaf 0x10216d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c45788f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0x16224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c6585b)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c434851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x1762b45582b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xf21dc39837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a232463889)) (.fork (leaf 0xde1b435863) (leaf 0x12681c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d459835) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e2844f88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x18624c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x115195) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2844e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1131cb)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x16625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x17e2ec578ab)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0xda19422825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e478881)) (.fork (leaf 0x1da2b45588d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c521d5cad5153a28dc57443a9951a2f5c5444399938a271c145439388b2140a1c5c6c3138e1a6a1c4cb150ea62edc3a643879426277a1bac37706ea09aa1c2c4e109590df67cf8fae85ef0bdc6fd437b85ee37e21b5c2f71bed0da617b8df486cf0bdc6f942bf857e342a1b0c2bf1a110d5615f8d0686a70afc6824351857e340a164c2c919f90d3e1648cfa867b0b2467c433b859233da19cc2c919e90b3e1678cde866f0b3c66e4335859e336a193c2cf19b10c961678cd68647002c667431f85c2321218ec2e119050c6e1708c8086330b8463f43178596318a16bc2d718a50c5616b8c5085b70b6c62242e385b6310a163cc3505c60b1c613431385c6308a188cb1111310c3e58686b0861b2c442fa430b961a175a02dcb0f00b50c263178ae110410c1e1b8826a860b2c5427083038d7a1d42180cb1d09ae0bfe178832885fb222450989e085f7222450988b085f3383c70882f385e62c7217bcdef000237c217ac8f711f62ca2177c17f16290b76589871b17321c6216acc5b01323172051c5f301462c5a167ccd3053e3352164ccf119e604263648b1502121b2c58b42c599c22d5c67142c39a1a343c098c131027e2c4c3748b14857f33fc1598d00857b330c6608b51193d002e0058cb1197d002e17782c305c2321c16f8c7905ba31a416b8c5905aa0afc16282c9059e0af40058fad1f562fa2005c00b17ed0af615e8c04859f0b3c60742c985923072162c2c518590afe15f8c3c85ab0b5462542c385c20b7c16582d705b6326c64e8c8b190a31d463b8c6d18ca314c62282f5058e0b0c6128c27184230540858c1285eb30d43318c3085df0b8416f82cb195a32bc64f82e9192e321463b8c6318b62d1c62e42e9993e32245a78c8a85c70b8c608829918250b8e1618c1485c331ec1508c7c85bf0b2c16e8c6685970b7c17082cb058e0b0c61b8c39186230946138c21182a040c60942e185b6311a16fc2d718a90b7616e82db05aa312216ec2d718ad0b6e61f800318810b5e626829d189d0b5615f82cb18750afe16282bf18550b1616482c518350b2616782c918190b3e16782d51f563ea45f342d580162fd2167c2bd18050b2e15f82c718510afe16282bf18310b1616482c518150b2616482cb1f523e9c5f242cb80162fca164c2bd18010b1e15f82c3182d0afe16282bf18110b1616282c71f4e3e945f142c780162fc2162c2bd17fd0b0e15f8c0705860b147d18fa117bd0b160058bec85870af45fd42bf857e0b0c7d28fa317c10b0e0058bee857f2ff415ecb0f17f1002e5858bea801300245cb800a857700245ca800a857300245c9800a856f00245c8800a856b00245c5800a800f00245bb800a800b001459c80068567001459b80068543001459a8006800700145998006800300045988002853f00045978002853b00045968002853300045958002852f2c445868b2485232c3c5858b2285172c345888b2084d72c2c5878b1e84c7002c57e800884bb002c57c80088497002c57b8008848f002c57a80088483002c5798008845b2bbc005422595d6002a107ca4d00150816525800a83ef26bc00541f3915e001a0f8c8ad000d07b6455800683cb22a400341e3914e001a0efc8a5000d0776451800683ab228400341d3913e001a0e5c89d000d072643c8002838f21dc00141b390ea000a0d6c8730005069e4388002834b21bc001419f8dbe001a0c9c6dd000d060636d800682f31b6400341778dae001a0bac6d5000d05ce369800682e31b44003416f8d9e001a0b6c6cd000d05ae34b800282bf182c003415d8c12001a0adc607000d055e302800682a71804003414b8bfe001a0a4c5fd000d050e2df8002826b16f4001412d8b76000a094c5b7000d049e2da8006824716cc003411d8b62001a08dc5ad000d04662d58006822f16a400341158b4e001a089c5a5000d04462bc8002821f15dc001410d8ae6000a085c5710005040e2b7800281f3001c2b6800481d3001c2b5800481c7001c2b4800481bf001c2b3800481bb001c2b2800481b7001c2b1800481b3000c2b0800081af000c2af800081ab000c2ae800081a7000c2ad800081a3000c2ac8000819f000c2ab8000819b00242aa800a819700242a9800a819300242a8800a817b151c00440b98a8a002205ac543001102ce29d8008816313b400440af89d60022056c4e7001102ae22980088153114400440a786020012052c2ff0009027617e800481270bec002409185f20012046c2f70009022e17a8004810f0b240004083858e0002040c2b9001101fe08d800480fb045c002407b822a001203cc113000901de088800480eb043c002407381be0002038c0db000101be06c800080db035c000406b81aa0002034c0b50009019e059800480cb02c40024063815e0012030c0ad000901760558004809f02a4002404d814e0012025c0a5000901260408000808f01f4000404580f20002021c073000901060388004807f01b4002403d80d6001201dc069000900e60338004806b0194002402d80c60012015c061000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16de2ca85b58c22184c14545b382520a5a2d8c9e1179e278a2d7cb150aba05bc3a645ad962e14cc2d385ab962e15ac2d4c09f0521169e58b80ff0ad916965428bd315190c1e1b68306846b08d458b45a38c5e1686428866881230f6404883de8b3b1c5c5894597962a05b40ba874a8b2b19b40a585938cf20a5a0dbc1b7037209aa2c8ca9f136e2a3a2c7cb490401162e11c80ed040515f6082822a8af311cc238826a8aef12d425f8b268aeb2c7422783308ae723d447f8296829719b40a586688ae309cc13e8b75104115be285845d0a0515b611c82328ad708ac11880790ad308ec14845678d1e1a445944565942a28445078a13052e1a243458b288ac73ca450b8f2a8abf07f45a182008abb1d2458a44918a56124229ccb15163a14e426f84a9065205fc046852f80ee0a42201c91d080513ee459828a88532c5c2aa86c715760e6450043f79eea14dc7bb403792a2253414b403396b60612018c44b1509008e33b864d0c2e1072006c0230aba00fc200855f0aba00fc01183f7053200342af80230aba15541cc8b170d8e2aec01f8a0105e60cba013c32b163900362af80230aba00fc58e832f08020cac52082f3001a1af450a81e2801b2c6c0198b13146200cc0138025004600c401b80030aba157c58e803f06562c4c13d8b1b085214bc14b84d309b626dc0064263934e13ea040cd491abd00ee6c9823f1b29003658d80331626008c01f855d08022c741958a41006e0094018842909da159419782f3141614dc0f186c70212009c01d800d0ac6098c15d81b5045e08ac040823d164e0f9c21384548ac715842b145658eba23cc52a4563962609ec58d84290c9a185c20e452f8a5e10aa2b0c67b0cfa13e22afcb150aba00fc01185388abb111458e455b88ce135c25145599482150a2abc13502d60a2a2aacb1710b217ac3ca84768aa72c4c3ab86e30d3a1c62260c5c7080d121e58b8b13090e13043e745518dd6153e351869a89f7218427d454b8cb2198c326454389462e3425344c789ae131a182c4df060914fe55c8399140913c60a481570cdd10d67ac82b71eb509ee417884304f610c65b8827287a31a8c1454383855210ca10bceb307de3ad2006c03316262c6c51884f1007e008c197840105e614fc58e832b1482028c14c843509e200fc011832f0a7e0f440128031163610a40068033162600dc00180270532085c012802309e200fc29f832f07a200c458d842900662c4c01b8003105e1b9427388510986055c1c18296842f13a410b820904e60f344218419083e10c430b864d0d5e07f40ab8542886b2c5c42c8434887720bc21d45439626147658d851b0a3a26dc354829709da22244f2438385e6009414c80110a860c243cc848507320e0a2a1c3cd083113ae5448bcb151d10c658d84290ba213ac20ec41d170a10621e8c53f004a009c0188037163600cc58984f107a210a42a18431162e216c051842b108609cc0e28476886b2c5c3638abb08ee10d450045479d0e3a6a218c217086209ca2a2cef3056a3bd228bcf790a2d150e0128031006e2c6c0198b1309e210a422c453f804600fc2788539162914f61b784188a771f4458b452f82ae193430b852e8a732c7426f832a8a5f0d5c20c44cb8c7618fc26584c88a5313442768a0688eb11d47c1451788ea3e02284ca11141e2ca2227c44f1639140630b864c87871b8c36183c289f72b6c57844f9956a2abc59444f1888a2c72277c4cb0cdd13b658d81e503e2238a275c5cb084113a613a8b6f04e1139e41786150c99134658d81cb03a6238a265cb9f0ce1132631d863f0cdd131e22b84a2898b2b7455a885515e1130e589871702ea1c5225cc4b91625078e5018bdd140d05760ae81e2898306040bb871283c7078c14b4487890e2c4a23bc477162d12f630885c48973064c0bc871288271aa414b41ed8826116421d842a83c72c6c0f181ed11c512ce1d98b7d0769078e0ae81e289532c5426f83ac892f1d643ae8b2889273ca424b8f2a892306ec28144759efa0ae47bf43839166246c43e887a801b00c404c80a308ea00cc5898b1b007e00dc0138023004a0a64006842908b210ac4218273036a2c5c1c18407162e2c7419784010656137c27082f315760e6458a848d8d8e2802244c85908ed121e0b6816f0e2512163cc8797051511e61cc8a8488ef2aec36387c6889724642254475888a2c72237c669175619aa236c8510c2a19a222dc7950f260a2a22cc82f0c2a192a229c61d0c9511463638b14886707441384413930a104a1c1c419070610721e8c429086620bc1e8444b922e0a2a0c4c189162910f658b87d117921f2221dc8430873070c13944378e922eec3a544358f2a0e62219c2750863210c215c64b17561922214c997130a107213dc84304f510865898b1b083e1a84353828b052e22cc43e88e4883f2c4c38a8bbb0e25104e4cb83630835078e0f182968487364c1218d94881720bc1e44409911a2a7c4ee4407923a1e5430e85c4880b2c5c3c78abb0f8d100e48d828a88032c741978b8106550fde58e8a4106550cbe1978b1c87a70ae429f43d18792107430a89970c950f3e44088e487932614311864a878f2c5408384d905dd0f1658b8abd0f8d0f0e14f87870d421a6a1e0c6c505150efe58a86c30e9109ee0da827a877b0fb41f4829087731b8c1c543ad8306) (ReplayFast.packedGroup 6 0x18267b586088e373da4304465f9ece197a38ccf650cbd10d67a184348e2f3d0421a45c19e7e1702306cf3d0b8115fe79d857e86f73b941bd436b9dc60daa2a2cee10a8a183477645458a8a3be238aceb70e273a84388ce8d0e1f39f4386ce670e173944383c2f91c750d5670583548e0738341aa43539c120d4a19ece070679183e701833a85f30d9c381860f1c020be4709460f8c1e3882381ce2b1c590bde6e782f68e03374417b43279b9a0c9a320cdcb064d0c666e483188c27371418a43678dfe0d9c3098dc30c82375a309c6131bc91bfe6d686fd9b2e186e6c086119ad6182e6ae86079a8e0d4669983398586347a192ccc705c50b0e2ff82c306a20ce46728cc506490b0e1618d108bff32cc2e7cc8d19410b5661082d486fb307c16a431f86fa0c7c3038f94863f0c7c7ce437d86fa173c3038f928b9f0c7c7cd4435886a3d5c3058f4c886b10d47b045c18b823d543058f4a8b8310d47af457f8afe3d4c3058f488aff10d47ae437b86f61834778437b8a8a3bf21b5c36b0c1a3bba1b5c5451df50da61b4860d1dd50da62a28ef686ab0d541b482f91c350da63078e2886ab38ac71a435386a60d5417c8e1886ab183c71343539c5638ca19ec33d06a60be470b43538c1e389219ece2b1c610cee19d833d05f2385219ec60f1c450cee7158e2e85ef0bdc19d86411bbd0cee3098dec864f0dec19386411bb90c9e3098dea86330dac18c86411bb50c663098de8862b0da418a86411bb10c563098de686270c4c1aa82db19d20cf2189c2c31a290b8e171835306760c9c67342e38586344a16ac3190bfe0b5418a82e30626186a144cf4f09c23d42142c28505060a242bf8b128ad715ac58b40e1853e04e408080e08b7b0a0c07982008b1f00042e7456d96261d6c2e04567853a18442de4549847203b42c7858a85370aec14d85488a9f0a7c2a74085853a02840424565962e03ec2b64263941e28442b385648013002413146fb853a12f2203c29d080d131600484c485f7001417d46ef954226fc543438b853e0e2a1dcc29f07711ba6661867f1981153626d800908921532370c64d1746194a0b2c27316ca09da0b1cb1302c62d4c0b243c3938e0f0a05bc2a1016d1b7e3a68b148dbb1d4c58a46db8f9e2c5a36cc7cd162d1b5e3e48b16800f001c43646d58e9e2c52369c75116291b4638e8b128d9f000443d46cd856e295215cc2b915a51b2e00288b08d930aec2a442cd80020b32186c0a3061916e600185b88d6b23b458d46b191d62c6a22ac29f01c10ad615a84548d5f0acc370469d853a0212017c299005d06160c28b14823f0acc08f416982d22c4a34dc1631625059e0b38b128d330a7c34d422f845e2c5a118c231162d0b0600382c0846708cc58b46978e322c4a34ac71316251a4e4718b1a8d231c54589468f91ca2c6a346c2bb15d11a2e4748b1a86630cc458e468986522c72343c00915e1171614e85c48d0b00242a643358472094429d42db866a0b6c6658cc10cfe330a16dccb105b500de75980371d6905860b08b128d072aec3c785a48d032c5409c810105dd139e2c484e68ceb2b8420c466b9a861d7c6a2466788c209aa332c0090a990c0e58a87570605198e58a83890b5e1d6c14b432b963a0ca419582e700820a4230dc61b18650b6e16d8cb88c1318247b9465f8c123dc216ac2d518bd17fe2ff8c6e8cb71d2c58a465991ce2c6a32bc0c3038217d232ac1ff16b2080a2fac29d06ca17d2323cd930fba3652322cd930fc63652321c76503620a5c00282908c8337540ec8dd28c7f36846d18d931b2a361c5b98d7e8c77028c05086398f8e2c5a31bc419169a108a31ac00106b2173a270c4e11639061e0c38b148af72a7454b8b2889132c5c11b8232878b109c2208422866f04bc1418278865b2c5c2f883c48647137c09284ae855b160c47241d9855a217c58b41d783b2075c135431d8be219a218bcb150d8e1572174c12f04e50b861968b1c85bf0a642bd40f581ea1abc58942cf962e1afc3eb87ca8597122458b42c99216241c14542c587d60f9c59342bf9cc60d34732400b858a0cdc15f82c905ae33bc167831d062e002c16582df05c2333c66882e90646322c661863918b90c8e6318c770646322c661865718d90c8e6428c73190632646548cb119750c5e18b8c9306460af4652431d86460af418e8ca9197a002c668433785863462162cd2d1a560cdc68d82c51a390cde16b8ceb069e0d8418dc2c31a2d0b5e19b831b05b632f416b831d19550c6e66682db196232e216dc2d7194e329417482c7191d0b5e163831719290b1e18d86350c6e0b5c16d861b058d18de16a8c608c6b17fc638461b963a186c618859f185d186e58a8c3100b230ba309cde1000e378a307ce1d000a387a306cee7089e3ba2305cb1b1e8e28cc7a246099ede2a8c7b646079f1e0aec7c8431f9f2e00247cc431d862e326418f85ff05be31d218bc31d0c0e0b5418b46078bfe31ca115c22b162d181658b86c7109a1f3a301cd9304ae3652300c45b08062a122ffcc6b014631b22fecb170d8e213420245f5811e02122bfc57f0c9517ce58d88b5130a16044724183951a2a3c48d845a82ff2c540bf80770305175e58d89851636162445988e48b9f0bac16645c3921216422e0c5850e3916fe2e887b68b7b243c2e685c48b77042405187c50455))) (q (ReplayFast.packedGroup 6 0x39bc71b870a925311d438c85171201249e36b8bc10c7123fe222835707b11c86227868880170df439089271a5e248c47f800a924f0c4c0054923832a346a483ceff137a3c021becce101ea338a16acb1b05aa16341be432d865a2c6a481cedd11963b6a480cf8d063d23fe16d82d691f718a42f585c48c5b04bc26b84ae8b0718b42cd858291eb19ac68e405380a6003401748f1944a288c14b40ef831a03ba21fc43f084923be22789a507c521f643e88930d9d22fe45f8a0891db10bc21248eb91062772474c2f1088a0f8a085c10b020619a208ac66f022a19a2473c6790b0e2094472cba10c99212658b85e71091238e33d867d1651238633b85e70ce5237e33b85e70cdd01460068051005d237658d86b10d6a163451981608df717ac37d48db9076162421548d9962628c4356841e91a719640ef868e91a32c5402b8b1509c6041c09d82ee919b0bb416648cb932e2c6a462c5f108dd10de21b8b14917f077450048bb825e12ec2524637888a18da45bcb150eae1aec36e48659d063a647558864915f22bc58b48b1936e2a22457cabb10dd21c643886b4915b0d0c1484869855221a2455c757052d22a678f8f2c8347350c0d18d44914f364c3f38d94914b19ac698860a8a2314441e942e39d260b1e7538ebc857b0b1c15e82e29147390472b47699a861da46a248a19e522894795489f8f2205a20cacd43032a35121ffceb307fe3ad244ecb150d7a28240c986d291371fac14b4899912a0a5a448c31b06c1045e58a83170d8e045a443cd430eca351243fcd691ae121ee17983e290f3143428148779b261fac6ca41cd839a073c1354875837e070413548739a861d8c6a2432d9bfa223c6ff4171957a17c419681710db1045e08b86d290cb1d4c38f875f1da61d9c1b5886490e32e74358486f962e1f5c3f2486d8d320a2a435ceab1d8121a609e827090cf135c25648658eda3c1c42e88639e26217e7908f3090bb1c5c30684750e320c6c28b836090b71f6414b48578dc61b9c145484b89b2204a424c7d90db121162e585c482f327740bc89e4907b09c45b082769067067c0b986da906319cc5d3866c9053223408ec68f023a1ad2412c5870cf21942411c12f103f12ec252481d8cee17a4337432389760c8a40dcb1b0b1228c434748198bda171240bc4d3095d20564c885890baa20ec3254813827a128a407c13d09be128a402cb170d8e17c456186388fbf20bc3ef4801824e047432647fb8cee174432747ef8f661f0a3ddc7bb162d087610c821d05dd048e3e683d8817f14ac58b40bb817602fc135411b93c61ecc08d81230d291fa61178b5b04610b7e14587d105bd1e8e3d181868a6b149c29a8a848fcb1afc36d47e390521f7e37288208fbb2c4c34d8b5502d11f6e2c082de8fab2c5c11c80fb0f591f4637986f105151f3e095826a8f9b028c33447cb855209f2375c6ed0dd60a2a2c1c58305bd1f260ec80a30cd118be317882b0cee17444c2864e8f8f054c0af866e8a9f1bac2a747c58ba619dc32747c393ca278c44486ab052d1f064f181e513b91efe4dc89bb05151ef644186ce8f77179c3ec87b98a762ee436c419d8a5614dc5424197832e06741de47b7839a03823dac26b036e03823d9ca13142a0a5a3d4c4f50f511eb658b8233169608d2019cb1500660eb23d5c50f0f532a8c543466788be199a3d3cabb162d1e8e15382b1164d03be07781668f3f0b641664791831a06441de4783831a06441484779937e27041454777930e2c6a0e3c1ad038e28020e4c1c90366280238fc2171d810eae47a8b1a8577260c15d883d07551c567868f1c86d33c0c76f83688e270c5475447119d1e3aa2387ce8f1d451c367348e7e8e1738f472946139c7a3962307c6130c1d1c1e6cc8dae8dff36646da46fd86a2360a359cd6d1b05190e6b68d8886730ce46af42c3858634ea30dcd211a7518461618d348c17348469a436786ce1c54766436786761c4c75d433b862a1c447524315862a1c3c748431585f21c3474042f985f21c2c73542f985f21c1c72a42f985f20c5419d83671c090be617c8e3e862b182418a86ff1b8d182630386fd1b61181e2f1861b1b35178e1a886111b090d461a8860b1add0d4619c86071ac10ce619283511a950c9616183391a6d0b0e19282c31a4512f63b181a90c850a7648c85cb053a1e242f684bc89830a742f184c08aa30a7c4e087970aa1177e4d585de8bff291c45f45fb958e17ea2fccae51135176657285f88b9f2b8c359454195c61762267c541099d0b1e163871e85c70b1c65a82e30bfe3322192c2c7064a173c65b4435886a182238dc4350e351c5e38b871a8eeb3c9c79b47739e4a3cda3b7cf271e691db67928f348ed73c2478c47679e123c5a3afced706f51d4e7588ec68ea33abc763474f9d623b123a6ceaf1d891d2e7438e9c8e933a2474d47459cbe39d239cce611ced1cde1aa8e488e071c0c72442f79b760bda399cdbd05ed1c066de87008e6336446d2472d9b1e3692395cd911b4d1c9e6b38d788017002c6ab47218016355238fccb506490b1e38f82c719211c7e6468ca2863f3e1c18f43619f0a0c7a1a7cf871f150c6e7c28f8a85af0b5c69f431385ae34f2005c2d70016350216dc3131a490b5e38f831b06c20d3c16d82d719d91c7e1898d288e3b0c4c693431f9f120c7a23acf7b08e9) (q (ReplayFast.packedGroup 6 0x34bc3054275886209d2367c88105921b3a573cb1715761dfc437885b0db51f2e0da87ca95cb213c30a866e95c718544104adf8f661afc5024ad9962a216418b4ad38ba619dc3284953953e1ecc4ab89e70d52254a568c46908d6210a553c201152f2d24101473192121cc2520c095052106861598592833306640d083bc93070ed45a483b68e632a7c2a2472b8e621cac6c98d951b1635fc5b98d7c91fb2a844ee47a38c9a055c325476b838609f23b3c011002a0c1c175844507b115165438bc9151d0df67318e6511fa2c6a1bdcb1507d60f9c3c887a2824714ac091436786f60d9a19ec37b0ecd0c6618c833c86270c4c6a8436985ae354a1b3c9830ed50d564c18f14865b151475c8ed085ab0da419682d506fa0d9a1a9c353065a0d5472549d186a6391a4c3c3531c8915162a2898686d73b541b5484381862a5a14ac29510862c4a200c40113a10ca658e8a09140a290417983288a7312a429c4a7981ba29e23cfc1c513391b9e13586670f3d01be2388aa680d701bc03545838dce160a077c0ef16251c0e06e870282e305c458b4acf953e26dc54349a389c212b248ac915134526c648d89b086e3117c1ac82d90b1d02160e780c306e20212566c4dd055e1992185c0990615186e38e861a9597173420345ef86ae111417883e0880f17bc2034ac986ae23a2493c927162d2b1e55c8a8e95832c4c2c48a31083d2ade55e8a8a956711a4235826a95631e145434a9d89a6136c54e42b98572238a555c84d0f1e1f7a554c88d163522c64828ab911612a9e4de8ab9075104ee769836a805f04ec02b802e953b0a1c13f8b26953716243474a97818a09aa54ac589163529e63d986ab13bd29be50988951409298645f8296907b076441e446588c611941354a5581861a72529c88d10351d7e3af8766868f0d1c1a58b268b3f0c9419c8081032a34ba02cc0590b3e2c52528c04b009a07fa527cebd149b261c76785448fd31fa458b406580c601a40ff405d80ba01940ff4a4b8c9e2e6432848ab8eb622aa524c84f10411e363c6878b05150d2e731834b1cc90d1e7328e63068e2c721a5c34b1639230e73288c3163513ee45a84fa93ff2c5409e89fe817f179c05f46258c4a322c65882bc948f0294148406183f601841004a45962e35f43238a439b0e36724a8cb130b122542431c98310c528ee55e8b1694732a844f24569847215a251bc363146b143c2814a258d522772511c9150bde171231fcda30c7e35f46c3456f86b614ac2b74a21936e1ecc5044a1f963a0b845bf80268f3f0bac1ac879e943b20ec3f94a1195721642453c8a710ee0a5a3f9c9850b1219322becb170a6615f20d7cd930fe636520d5c1ab035e2c9a506c9831e2527fe26f82ee905b20b4516868c93fb138426b8ab914150f761ef8b7f07b9223e4478b1a93f3271c589487b912e21ea4f9c84f0c7127ae17982f113d3282c5db8a0489532c7458a805509be009c02184a893cf2a7c4db89c693b720ac2ea864a93a3009c19784e105e628024e3c9df176627924e1c78f15762a424dac8970d9d26ce5508a90936326fc3dec8b30f7926be1a48b2691d702ac0578b268f4f0a2c3bc88ea80d701ac07087a68817162420549ad936e2ae454849ab936e2ae42258a90934718a440c499d95762a124cdc4b1102d266646583570845265e1ab80c1088a23b20d4cd431a8a06a40d882908b2719dc2c9499582c201ec34d41839576060a4c9c66d174a19c24c7c1fb00fa07fa3f1c8510fc5263651a84a680b3016458e498b8c32193a23ccabb08f1241e65882bc92070acc14b4865931a265459442898512240c4838e731d0a39b4432485d851221723afc9030ebd0da6483890306d115fe144857e8a8b240c2a2471d86fa1c72307c32d0c1d0cf6196833c8c0f0df416a86071b690d4e19683528e6f0cb439b431386fa0c4a16dc37d05b50b0e16a837d05850b5e1be82d6862b0b54196837d062a3a8a37ec37d05aa1bf22f1c37d05aa178a19dc2d5065a0df419d42f985aa0df419682f91cfd184616a837d0c2118261be82d50c11262616a837d0c0e36ba19cc37d05aa0ce2192c37d05aa0c9215ec37d05aa0af21a8c37d05aa0d446c4472780161c9a389c37d065a0b54389471785121c5a21ac28908691c6e144871a8b830a242e0460d851218323b5c9070ed51d9e483876686d7240c1b5437b92063b641bd4987920e3c124c1c9071e0d25f64ca868c820b041422a497b82c200f40b34137826e04ec1354977828a051c13547f580763682381c0df0b3216522b6cb130ada16143ad87028fe71fd43f9829692e7111420c4971921a243c1454901957622c654f88b08da32c4c368870397661672380c4df0282128a118c1d910b208c21fdcd9304aa36521f9c3f307f62c9a193c32d1206241c1448b171afe00ec3598d9d0dfe36e4193870106a61c0c72287451cb6151c738874d1d0a1d7c74b87671d561db476087171da611d41b589011e0e145c78987191e423cc430649638f1e2af45424961962e2aec36386da92bf330c33f8cc092bb322430c8c8a85c73a2c10b82e292af26dc3d989e292ab04f4154827892a7222c14b495190761a42478cf2911e23caa4a7c2d506fa0c9404083390cd634c24a6c4a5171e129a4a5cb15055225260838186928f393c73989439cae24e671b8e40925b) (ReplayFast.packedGroup 6 0x25ce1b9890912e5163e183858e979f292c3288bc98b1a0582591c45b15212bde3b086cc92bb0a0415182788c4318842c0864a929f1df437d489188ea145c44847f586ea163a3a4cf1b1e3e2c8a38cc7190a2d16be2c986610b5d0fde57b83f70e91167e3fa895d0b3d0b5657b895d0fea0b52193caf707ee0c9a144caf707ee0a2242ec7f512ba253a3a5c3f710b91c3657b870c8c0f25743fa86068a8f2bdc3a5436995ee151a161c95d05850c5657b895d0fea0da418a46fd92ba1fd437e45e392ba1fd42f1433b95ee1fd44ae8369067518464ae86108c1325743fa8608931325743fa8988864b257419242bd92ba0af2040c7f501010d463fa895d06a11c9e3fa872680171fd40058d671af51c4e57b87f512ba0da4389447587ee11d228bc3f70a2d2f1e57b8e8297871fd46b24bc18fea358a5dfcaf71d09063e0c782c08793192c1e4863108312ef635e819f16d9216e35e8a1516d91f5e3eb885a925303dc22a42f98fea2bdc4ae8e4f05f11f261fb871b1251169e01d8d7c845f2c5c07f8b170472169c3e4822e9777367c6b486b287e30fc41484bb18d4a23f219cc7f512ba1844040892306712e8e1268b26973b1acc37fc6ff06312ac65508ab095ff03ac599406795162f6c57f404180ce0104523444d889a1a124fcc0f316650fde1fb8f75158a3dda1fbc3f7162d25ee6c6863e833315cc58e84d705e211141984197832e066416248cf8fa2214441042558c9e2e6c329425184aa094414847f59ab207146ad47a5962e35fc6c587f48757398c1d58e648f4314c434241bd89b62c120b5c357037a05ac5c78418870f14ac58341bd82d6290c4fc81e5018203140618b1b0c322e3c58e8999176206f41c38b9706e22e820dec1e514862c6c5d881d513f206f435886b5173a16044bd8b0311260bea1c3c1bd162625ec09784a50cce0e1c5ca87a50f42233c3254b93941a3c8227ec3bd076105ae0f2816b163627e40de8ba3148613f45478985176225ec5cb8975172525ee002897a976328cc3498589162612ec5caca1313c925ee5898b9512f51f3e47188390fe504ce09987ce92f72c4c097828312f615245cc4baf930224ba5d6c70b17531c1c3074ba381d2037c5d18b0311261ecc4f44ba3948607945ba4ba18cce25dc2524b998ad20a4404a8202972f284c4e34b9581ea03cc1c3416b9636290c0f28b75130a100c0b5838712de2e4e58d86b50d622cfc2c68b9d162603cc097828302c12e461f08b4b07c5290e0e981f113d107ce6b4803b1ae2290a0eac1d503e627a25c7c44516392e2e26889e897132cac2534b878ad21eb25c2cb1d09be1a225c1c9851196108a5c0c95d1962257c19242358ad208d2483c95d120d2dfe6b98d87165907960e581e513d12df604c864e96f7261c72d438596560e122a0c5410bed2de604c81fa89fb03a406f84fd0f6627a227ec9f9000a077427e81bd0a1e15bc4e389df13ca2c4c07a8b2b025e0a0c100897b0ad12dde05083d8960f11741b7887889fb2c7444a889303ba0bcc4fc81c5160e2c0c14c852b09fa15e4050844507b12c1e2b78b0696e70e3c1f149f9962e1b1c45f84e116e627e44f44b07938e27945898b2b160d27e60e981cb11262c7458b845b16ea224c22d82990396111420e8b1b018626642c084d1165612b42538667025e27e25bacb1b0b0222d44c286b096e7037c07487b296df11744114583916a160a464c8c71192192a5b6ca0717a228225b5c0f501e62772402cb1710b220125b3c28303860ba25b2c6210fb52d8618c8d9d1b652d7e03f829096bb01c411543db87b22e0c1ed4b5596aa2a125adc2e314992d660da827896af0ebc03183b686330da418c42d586d20b52307c3690c1d19061b486408e670da439942f786d20bda17cc36905f12d565e28a8e96a32a4c4714b4f8c2e0d664c2897885cb0d6417282cc80ef01dc03a8166969b0aa413845078a0e1b225a4cb1710b21b1c2f38926968f28fc0044b4594a21f040cf829680f301e41484b4380b2166c177404f87c6013c1ec47cb85061f2a59fcb1b165612ec469858916252cf64c885890c95218e26f85428e93390472e8b3b0e723a143a48e970e9a3aac3af8ec10eda04ec431885c967739744a34b3995c2244c5424b378c2a20ac410487f9b4218fc323887e966b14ac3628b169667146c0fd4b3195462a840fd4b2f8b362bd23b8cd430ee23512596c03b1b392cae5198b1a940728045ec8a02964b216436387d29647158c7964b219cc6399415f88ac963f219c5b1855a8dbb1b74369805909c21a2258cc2950c952c460028296961f08e41004b0d840207f414a8b0b8132192a584cae1090a26b2583c12f09491b8e06880d50dc61a8c3608af293872b844e14b05847a08dc5934b038f0e1e241454b019cc615cc7324aff86e62a121e3cb15055204f41e34afd8f5a08e42d54afb95a62e643e243699b820a546df42d786d20b5c57c8d3885af0b5c6a84af99a8635146988b6b1a5d2bde73d83731cf12bd630f87da95e71de44364af189c2128a577c0c1083913ce55184f3151907e65b681f895db00d4015c02b02d12bae27084d7141104562f8811495d326dc2a2486788ce219a528c9df179a278a440cb15024a0bba313c6270c560a2a02ec2910ad2025402e806514a202da218cd1d0c362c4c6a68d4f032a)))) (q (q (ReplayFast.packedGroup 6 0x29844af8cad9752191c6024cab980a1bf43238ba8994b2c4c1418ca495532aa43474ca998d22792653c9b7022d20ce22e881e88ef18e441986da822f2c5c55d8b150d8e11dc4b081171067054c4194ca581e6059a651c87716ef0fec5bb4ca196420a845804c9d8f1e2a22419ca09117e20cc14b453b88be12921a7c5e70a750c7e1a7831e993724bc3d94c998c320a5412a4c9588e611c464a4c978bd619a264ac84316cd2f8e06e8be299273af41b5438390860e0a648c2a916b1323e604836a98ab2c544288c54989b31345804c8d8af21fd21edc0a307b5322e58a884d0de6166c18b486d8fa221b23dec7bf0f7a0a2a632c42d074e109c6324c73867a31ca644c03b0dfe311c35949c3953e270a643c7b3052e05d45284945965617ca497c5d3128a24ba642c7a3052d320e287835b0921316e605854718b531663af8c58990315cc3494c7f9c862f1c71b4c7d85161efc35289dc98f71c0c3d94c79962a214458b85fd0d8e045c55d85e710bd0d8636388be86370c6c1b04c778f6627a263ac8430f9531ce1b5874a86ef14ac1bb4c71962e00ec68e82db05ae35a46ba8d7f1b16368469c864103e62f043058cb1057931be42d89a516da2f8c40e87b2948b29146084c6d8b020a2a611c69f052d276e4c8858113b51c567218bc68aff0af430544939ce22f0a21acf111e3e3ccc3068435069e0c7c611857f1e5a3cbc2498f0b0e2931ae71b8bc698930d6c16283de938726dc4e143fd9ad235c432183fc98433ab47604bc78c262f1c727870a980b35a42f18ba90b4e26225dfc17513bd2e8e6c98d950c062e8a5bbcb771a8514f6222853c86f30de4466499981ae033c60246cf916603643674733930a2662371c0d90f261b8a1a9c73306a50bde17b83528e6f1ccc39b447585ee1cda1a7c475069d0c6e23a831a8a8f2efc2a34c0b977e3a625e1cbbf1d2d0c4e1898bc285af0b5c5e146419b7219025e0cd4f17812b165628537162d06ee0dd8c209613244c5844afd95fa2c5a5b2cc0b16250e1e0dd8386965f1bcc5974a79937a12aa4ddc0e314f1253e1f6853306ae111404f82f107c91ea64de87a88f3707143cd478b8b96253a172c8b516c90b4616882e480d701c4035454f8f1626ec362854e80b7016402d430f81ea0c3a188c2f306212dfe6248bba8e0f2dfc5dd460f8e0e183a4f9cb170be227ca634c2630f66174c12a47cb82421f2a4c4c9890c1d319e72d8e70816f025405b4abf906a209c28447c98ebe3b043e44687957e1a1a632cb0516a5318e6ce86fe989331245bf4c6181ea07ea5f1c0df17c5181e00285688633181c18c4b5985062d6262fc5490a1e017262ec283038609e25d3c593174e165262dc74d1d561d7c7608c5982761d2e78d8f0b0ac61d2a5f7c86117dd315e04086428e0f1bf401d870698ab166c2ae4c53941a3c3c7908f1f1e623cb4448c60d0afe224228bc60d0a2d314658b8ac30be221643638926858f0b1c1b54c4f814619ba218c43117812f1e7378bc69877390461d4c499892367261acb151a62065417c465f986a0f8a2dac5930b6a194228bc4350afe11d432f834f0a2e0c7a5d2c1ab052121be3dd886f052d0b3e5d282ce989b0acc5904c4b91c60952624c6471afd3106620860e8fbb1f740b480f513b9311e64f8d1d162632c44af859e965b2cb458b4c4586aa3c82621c28104f931066158706987f28644714c3d9a3a2c4c58a8d31032a23ea61dce57185d0fc65c8804f07e10ff65dd803b1b390fd67598eb507ea0ff45934c3986ae0b141f14489962e0a9c2444c379b6e190261ac04f148f010c5234c339a9a2f02618cb0503fd2dde25e8d4486ef0ddc5bb4c2f9cda2f1a47dc60b01011df63be88fa96a707f45a981fe985b02046b940918fd202442b443519962257c1a84c2b81021aca614c357184f0ef42d44c259cc639941be88f91651308e32f8516975b2eb43864c218a56119260fc0a10cad30763598ba8983739b45e38e928417082410583d898331d9c42143439cc60d0c732492d925a2f1a60bc4f9152125662e98959125d305608b885e98272f9400288a68ec7350c6a281a905421d8a5ddcd731afa29146c38bba8b530f8c1ef82e70b5130466d9831894c3327c658895f0df91f2609d876d141a3c84798860d0f91058e01f81628b7b06d4289823d0b790b3617582cc88cb119443c46098c12183a42fc89d14c11d2e3b68a0d10be1d2a607c5870cb130367948a171e55302e3ab86a90d2d302674a8ea7042e3af23fac7f504d5301e17c8e3690a71c2c386477b8ef61df4145468790a61a1a602c45b0df51e7e0e181b50f3e2c5a601c0eb08a930062c286790dc11b063638aea8d331b0434c466386062c5414b85990cc52ffe152827f04f12ff62c986e097f72c4c50a86a916da05bc16e4bf996261d6c2c2859c97e334bc5f88b148ad702442b54bf18c222fc25fbc10901ea11525fac8951426282a5f9c1b512a9224621a865f11210fe61ff82911d660fe475a4bf1810223d42cf492d9c9e390c72b892c97df26a43434bed903a0a5a5f5c5cd0df5081e10384548d57037407186ab12ad081e103820097d3222c5ca47658a6e14ac2c847638ec61d9414b4be78b360a2a5f2cd9304a236525f1c5930e0616645d3cba70ce52f86073845497bf0a8414b4bd9860e10625e8c2551635) (q (ReplayFast.packedGroup 6 0xebc44780831992210c14f806d16620a541418b1b15821fcc2ed89cf0b2628f43ae88bc8bb722b43f981350ac22a122b5ca870d1a150450789e513c6069c2ab42318b3619c40678545150e2a3c58b85371572176c185888b0ad622ac20982970f662ecc5178a290d7a1abc2b0823f09de19b405182308bb7033c06885db0bbe17643ce830d0b421e6a346c8410d192776447839518c2277245ec8f30d9922165188b1a8a8315145438a8f026a2ae42b084ef02920c2c2a0830c8bf717342e98731153e16445088b170a6e2ad4557856b08261ecc5188a2f1452279c471888509de22e418685fb117915ae00187031802076426580a30ad534fe2e58d3f11662c6a69fcd3f116a2c6a69fc3c3051519c633b81490ce134f658e812509be128a69dcb171a52300213bc295105e09da693c5931a4d34de07a86a504011ade35b869f10d934d601f81689a67152402e4d2d8d861d244e78a088647199c1914d2b811e06e40fd46538b26194a694c29517e527e611c818d023d07e6079851b03f227e2693c933126e19c2315c593052e17a433845a18b3618ac2d04d258f0a2a845464d2380aa0eb2690c88f138d347e58986a112a118b622b862c973702540fe468b97361a2a015c783052200ac1d64af595ea016468cc9ff1639303e14b8573181d345e46985929a2b2c5409e84df055223b2689c50f06c60eba476c033030e01544764d11830e00d41774d0f9056193432785870ba21eca5abc09507da0eca452c8a508610ede5ab8a47076d15b6589882f0dca15b23e0c6ad15421f0211ac235162d2ade570891312c72adc5ed896298d32a7c6344c9d95763272686c6ad1542278a685c2f30d11342658e84450601341e04a8b529a0b085c7604d038d460ee2680c125094d1b86551850f15190dd60da82830a91004600a801106ea14ac1ec4575963a113c2ba8b41065d1b2e59584a483cb079436546538dc2194c326809911960eba67fcc330cd610c267ec131094923ee6978b151626346c33588fa936b220c4da4cfb8b060f0c1454cf9930a239a67bc77f15760ea267acb1d09ae0bb43444cf38f2e0e2a5bfcb7f07f9025e04c8097081526ce3c289b299e3223c4c14cef8f4622aa571c88f05b22b8c4ee452f808614ba19fc33f160923be1f482e711dd23f635688fc99db0fb402583b281df04940774ceb831a03ec0c349ad9542244c4d64927962e213c4934ce9962a049426f8cd099cf0a3c1004ce589c2135c26f8a010d862c523a4c6c310d9145e78d8f111e3e1d24799851680c7074c0f88a048097018c02583de914b1c7458a8d311a7222925b9cd710f4a363443f438187022dca671c0590601338630c841881df12ec0774c6995c224245434c5b9e16316a497c991125d2626570898918d22c7226ac12509aa337e25a84a698d30d5c31b49898c2a2a7c4c48add15ae2c744c8888d16262c5409284df0946129c4de8a3313ca31a440085870d2529760bb89de93132c4c58a812510c62c7234ecd7f1311179652e8a57141506a62f285c48347023c34e419b9a8635140d48b130cd62c540d1819a933b1e3c4ce4cdd838a1e145a94cd995722ce2668c19100aa00ca60ecabb0bce1f4a5d1cd69162e35fc01d83148b4f35a458b8d7f0076307218cc9070e3a34e4619860b01020ff46b485e30632169c37f462d897618b2324c9910b12192205dc80f017604f426f8b8d094d2cf609e84a6915b13ec5a746658b9a2cf2292c8510fbd0ab65d1833f05590d361a688ac889311242928664811b009c046868897bb0bcc3444ae394622c6a445c88b172d270e427878f15c526be2428a8686db0db4166497f9212270a380c013002a11cc38040bb963628c444680bb13221624349882f0c2a1e8c400895291db03ec14846038ad20d14582418b8202062a156cd931b2a180c5f2824d068a26ba05dcb1b146233644bf888d055a33445ee844506de203c2388473017623b25eecbdd111a170c56789e7136e27c4367848499b71a8c27d4cd986ae18da66bc7690ee20a5a665c6eb199533563548a150b6131fe6178c7f06860afc5f28ba899a30d5c6684cd39e360fda668ccd1101e334c431813c99a7185441789bd10e32c6c446887099a32b8431b482990522c6a529cb1b1322294c58d4ccf8be22c5a209c7b313c62fa42094bfd905e2ff2666c531089921c658d88710b121b82571c82f15c5102651886a31382102255bc78f156d157e2af81fd01322cf2512c13d095d066e0cd82908f93390459d8e5d17861ce475585470ea61f22508c905142121c658d858913222a7c51889c7144a1a4c0f88592855b2c6c45a82ac82832cac2564139828204e2129c8711635093e129824f0521332e3518690914b22944918c3299931aa450a89e08daf2c6c27d881a833f1aa42c9408b8116024c170417382e6067c36b45238a461132663c0590cd131f65568c7c998b0bcc1704cc38116024c2ba48a58c3630cc4528bc09983213c18e470189be1c042518139827209aa65fc4450849001e11f800697bb24241b9863695172a2c5ee8a868d0726dc3414cbd9b3a190265dc7e7162209425dcca0b1772281a65cca1502ee16c265bce5b0e720da472083f71cae0ffc590828893b7161c33c864c8c3f187c4ed4cb581461ee63dc8b168db317c436c4cb3852a1932657cc9f1962) (ReplayFast.packedGroup 6 0x25d44b5896f082a04342308ba11636120c20588db0b12081c58c8278821b03042098a4b0cf219dc3d989b7162a19ac64f8cb112be34bc30880811ec6069c08681d904ce36ac61b835306d6077c52c8bc5152627a42328e8b1c9e2c547b186771afe1c1c60889d11cb61ce44a385471786169c4968e930ad63ab402c87530cd204d40a18895092d043664f895f0c2202040e2810d08b612145818dab07fa30dc1a98284892f215c455838883bf19e433b87b3136e19f454789c7156a2abc2b08497147a28a4366895703be067a209ca2f15321a321b5c9b70cee19e454f8413145e26dc33b8679153e16441b584128ad73a2c7498ead0ea63d8c09a854113d20ca444a86bd0b250dae5148560850b35fc7858e4f193e257c3088081038a00ec0868485160636ac13c8b591ad2169c60882951a36390c49689d10c96301c59d8e5d181638dc4618e950e721c4c75685471d861d4c19e836b0e95069e0d381ad138e29644f4410d821a0a1422c82788aaf03040358633013a210c2a98965053e155c3cc8d290c96162458d455789f62c6a2a9c09d10860a7c4b78b17133213ec58d44658cee19e43638a21147a28fc47144518946203c2288aea84b307144bb8965149619dc33c857914e6140c25184e10a562c5c58e880f162a1b1c510406b90860a7c061897712ca027431980c1149603144ba896b082e25bc035857903ae140c562852704b2119458a8b1b0aa622b212cc4a309c21b2c33b8679144226dc3d981091416115407a89e10396164c35e8b150e022c72035c06b12de25d45458bdb15762a12035c0c510ea25d40618977018201ac58a86330a4a02744b2855712de25d4545856b162e14dc15582a304b225d4060863300d62c542928dab0c4a1c7416b8c9f1962257c1618cff1aee19ac6978611010235cc6c6863f186e35fc3838c1113a2002c39583531c9e396c39c89470a8e2c747b18965013a292c79c841712de105420785850b8a245405183d907be0bc455a8e9f15422a7c18585a71d160adc496821717860b143a68eab0d9212dc09a458590860a7c27d8b1a8ad72f6c542455784f20a5432585891635154e24885548a8b3aac2a0cf63157204d2035c843053e031404e897512de18cc5458bdb150a01ac43a854109f62c6a2a0c6fb0b8a2c5c05182a90a6e08aa232c86316390ed64db8ac6826b3c2c09a43b380e62d721b5c36b042e3af2103c25904ca081a07bc53708aa2ae407b8c2686172a645a842e38dee1be432542318d120bbc0438071108508465f888fa83771ecc4f0407987a212a403c41359d3e1c7c1718c72813b2c741188843061626f406181bb162a04dc06089750c66027414f897512d625bc2e588ad1635027604e85d310c61c0405d84df0e62084204ec07100da01cc4de8b15013225d420b896f081e1c0426f83b5026a1ea454283b3075e07ec0fe8abb013a096458b8d110ad10f460c38d1116bd0ed614f897512d625bc4568b1a861706ec58a880f1639097e58e832f16820cc2118c1bb162a105c20a840f04622c740dd8b15101e25d406280c303762c5406085d30c6626f43338579027a02ec26f8731042108c612f809912ea25bc04183af076a2a8c58e8087137a2c54238813d09be2e145478545150e0cc402a8b17038a0294154853707da0ef447680fb0461097e4078b1c846301fc1194211931a34ec4a94141911e2c7426b84a3025e2c6c2c4814109f506ee2b58d3f0186030404c8975082e25bc207863304be0c2c1088231018217344b7897504be0c2c2b58b1d0186031420b863307a2119458d8ac5116a22cc1cc8a9108b606ec58b43d18ba617344b78975061625ac4db880f07a222d458d42118a82146c1d7821110f2154c09a8a8a8a8326dc4b78975061602644b589650a8222d458d45418aae02643658bb3145e28a44bb854115c6344a2abc68d0aae284c5078a150b2615042778d130a1e05241d987b3115627742c285990b720a5440045578132271c4f1888f034e0ebc2ab87aa87a3222c45583d116561b2c1c28cfd12ee198c0008b9f05161b0c36a43d1911622ac2098cd50e0630042c28bfd03b20a5419b8279026225dc34b800107a108c606085cd12de25d469f825f061625ac20b84150c66154c4db82310bf5154e58e8b1b09f60a7c1b88842861707140e18a8a84bf26dc12f421181860b6458d884312ee0a7c0758c0309f607f4108855484bf2a7c20780991546105c1d783b31a7e25bc4ba879f0ad62c74061825f05b2210c4bb8aff0a86266c13f828709b60b1212fc40f01322a8c20b83af111e15ac319896b0182030c69f896f12ea1e7c1d9809d0bb60c2c2ee825f050e09fc58e84a3094a02b426d82c4828305041988553190117764478099166203d458d8a3105fa1fcc664859286172a8c04c829509962cc44c78065029204b407a82910616000c2ee87b30bfe27843658a3112ee000445c45db916a2c6a2b5cd3f0182030c062809912ea25ac20b896512de10542078633137a15ac088810d0cce15e43cf823115462a7c5498a99075e020c421806d16620a54141864d0da219f433d875d092e13e45a3456b937a030469f80c3018a25d44b5841712ca25bc20a86330cce15e43cf85fb110a15ac319840f12de105c4b58975018210544de80c50186199c2bc879f0bf6221404c8aa31532))) (q (q (ReplayFast.packedGroup 6 0x2a12331c1090d8e27fa31fc4ff150902de04f80b68c7b09b413081fe8c032c4c37586908bff0a0c3b5446b88d6128a2fdcb1d05ce097c05285f597220f8458b80a3109e10122efc0d901aa03d457945dd962a13644a445db96361a2c35a449b847a126a2e6c4030339111e22386848937126c1e9405180a209aa2e2c5c90bc21712171c2f3138a0b8a108c9070421169e28d8b9a8b3f21742cf8b128b2300ec43b8b1685bf0a2c2cd82de8b0b0a5441582728af7034469643138626350c16b82db1a3a346c5b48d448ad70d7c48f44cd963628cc266402b80562c4a2abcb2f15e90e961d28c648123024458b420796e2081a2a9cc0f163515064768b148a6f03443a4425384a6237228bcc7f1639055e0dc8156894320bc694449799a22c52248cceb162912264dc89b488fb18542924435947e1a1a218c4350a2d102e5468bd5150d0de63788cf281df03bc589436b889e2f72176c7eb19750b8e06986ce853733fc452403181a6036455c803084b3006c00b819a8447008400e819a83af247442241a98c9e0a545e7414195c22cbc0a041a7877a2e420abc0a10be9050e2bd8c168283100c5a74049866200e43444045808a01245a9410d890a0432096cabb0c0104367b189b7159e336474f82171d561d3409a40818102043400a8d1d05b60b5c48384311aee35a45b98f6300161cac589897512d6105c4b78415081e18cc58d8e37116a22cc39b8f3901262c747278d3d09c2135c26d84d3162a26dc45d879f025e311c25283fd097e19044c38e5b0e7204b468e82db05ae241c2188d771ad22dcc320898700161cac39b8e4f1cb61ce44db8b1d162612144ce8acf0f5633645428b171afe3a2c74f837519120da45ab82171c82251c3a68b211cae2f0c6178544825b36ac19b8c1103b2251c3818547025a116c58b85a712ba24b460581431572216c40e8140828726dc3cf8e9f042e0b14755874d172204d4175876510860f7c1118be082831ecc14b889513d104b64db8acf150a3a2c55d8ab91786169c74f8eab125a1d4c2a0410d810225d44b5896f021a02043c4897512de2a84545410d963622b455089c10f0e2a1a04ec5c70351024e2518b630959020600a80c5162625d44b5841712ca25bc2078633117634f40978b1b162a128c36584e1163a135c04e812f09462c6c58e84d709c222d43658d3d162a22ec4b58965021a020458e88b512d6028c0a4812d09f61efc36180930be231bc58b81d910a2074419b40938ece14ac5628b171412216463d408189de055c31e86790f66020427d87bf0d8614a4575829714b6024a086c4a3163a135c270896b12ca209408686770f6626dc0e1850f146e2b142288491162d043627781c30a1e28dc56280bf14421b1c2488b16813b210c0eb829f115a027469e8b1512d604b42e3808109de19e43d9409d904a02742f0867709dd027604e85eb162e14ac51b409d8f6604bc2e28a6914e62a0412c40938d3e2942040c099025e1b2c45d85cb0b9a0a0c2878d13136e223c4f081c318c101ae4db8aa10fdd005606280c300d602040498b1d0af2005416c87f48127024c06180c5010215e44b2809d0c660304525810d1636162458e864b101e21040a18b14821b030c062808100d600542bc87f51639024e040806b0182259404e8633149619dc20a80c3018a15e44258b15163a135c1bc82ed0ab6219c58f888f066204c45958b1b0b121a4c5b28572810301ac0608965013a18cc5258677082e25bc20a81a705362c540408ad109460994134809313320432049cb1d19ea233417683310072024c2d6410d963a23341768140810301ac000809d12ea25bc040899903be22d458d40818c4a1c7416b80c1193e32c44af82c305362c5467f8d770cd634bc30880811ae6363431f800b0e5635fc383864106a62c5c0d38f6312ca02743198a4b0cee19e479c897512d625bc20a89b70f660b8c13382651b56129c2a18c1116560dac68689d11d16169c7218b3b1cba2f0c39c8369081626dc55c810d1509102e74f82171d561d34635813485c726dc4b7897512ca1e7c2098a4b0cf219dc3d989b71636102c5188589066e192c14a827902622d942c9888909a21a4c4f488f30ac10a6e03580010182259404e863312ea25bc58d88b5081616243258d29162e26640ef42858f420b120efc45b08f1069e0d381df09be2c720efc0c100d602743198415081e25d44b789b70f3e077c22f8b1d05b20db20efcb1d12de25d44b28a4b0826077c5508aa309c225ac26b84d309b6050c1b680870942127c54a84590c960a5414d827903b22c6c52586790cee1ecc4db841314620a145188295136e001417e80f50d460b8c3828201115a1b7c2aa80590c060cba142c59311561af46648a2111821b342b041a7962a137c58e4143936e223c58d8a310b121a4c664859311e61584521406b818a030c03581431546210c0608965013a18cc52586770cf225d420b896f082a103c20989b70f66143c4e38a8b15d22a3c0ef836b111e071458b85370ac22c5415b8101159a122428c81a684b3278c5fb8a08834f0b144c1414388fa2e82035c0c312ee01ac56884a309ae2c72035c633018a030c0608c9f12ca02744af884300d6105c0e282590aa6155c58a8d2f0cd6189438e8cb1058633fc16b800b1aee1cac30880811ae6363431f89771e72) (ReplayFast.packedGroup 6 0x111449a893b198e168411843439d92269445641598076257c64f8cb119121bfc2c486b30b3e346c0ac8b310132072422c42bf9d16393c72d873906d22c5c58e8e371c82251c72b8bc30faa1a347498c2f057e0d0c02e457b8e8e1d045b6453f98361a32292ccb106721494623408b84da18c413080830116330c421805900da2de440c43b790a2216c3a08ba685c31a2417083ad081a0eda0ddc255119219e433b81ba886b2c747278b210e890dae58e8e4f1642319a003c435101220444068ad11e721aac6b487271a5e0c4c6ba872b162a26f4056863115722b5c56e8ae11d92031406180c10af2327c6588f631162257c48388051d16084438e803b1a720a6c5b983fd0c820d4c29f80070d7a1b1c6bf86b30dfe27440f284eb10ce1ca458e8e4f1a8a396c39c894706d22f0c3468e93125a182468d83750af62c6a003c53f086a18c458a880917c62ae44088ad1137a02b41378a6f000e297c225859b18aa20c41c48ba709c219dc0ba84a71656255a003c435162a26f45688b1d0a7e0314061857915ba2b5c55c87ff10122044406863109d62a8c43380590b36001c50a885b15d627a451e889706d60c2c2f6828a8af738dc6508c3a83cb2ae4225859b10622e9c37e8263148607540f240078b3601644de8a6f100a18c45f186ab04da098414b8593088a207404e832913420a2c2848001112e210c500806d0e5e001a29fc4350c622c544048be3018a030c2bc8ab91022203456889bd01aa036414f86c30a6e21e44218a6f0d3e2c74222881d010e2e9c36e872f140615ec4998a88886b2b4458a89bd0c6210d406880d50d860314061857910a22ae41bc879714de1a7c2058a850b26273c425853e90f31b0c55c837914de308a43bc79719b110d671b8b1b15a23ce43558d690e4e34bc1898d750e562c544de80ad04da18c413080c5018603042bc8c9f19623d8c508895f086a241c4288b1d15723a2c1088ec90e3a34e414d8b7307fa1cdc320898710ee2c544288be31572245c48c844b0fa2166c418838910ce19dc546816b190d21de5638963150a2a8c58b8d7f101600ec35988670dfe166c72084851c9e397459d8e5700021ce42a38bc310861a340368e930402018461782391641219e58a8be3157220c41c486770f6627a444a829710b61d8451f830a886b21445f18ab919b226944898435103a2b1c3d989e9112e225424282970b36216c4188a3d061519be33e89a10cdd219644a82970b26212c04e4007800e080242fc05909c21d1c17747f193ca2ed44f046af8fe21aba355c7850d55217626f898c8dfb225469346b58dfa00ec37f46ab937a02b413780c501862b442bc8aa11572102c35a8a8910122b5c56e86ab0cee19e4131885d094e13845058b1d112a137c44e85928d57030c0628579122e26f40568aa10d6a0a7456880c104de099c318885f1096245c55c829d154220ac4de808710ca127c59586ab10ce284c5d38b1d00b211143444867965627944f18a050d4a042458d828b11122d0c5d348659572129c5e884e10ba22c7426f8b1517c61ecc4fe889d1131217e421829f00e20a2c41880590b36346242ecb2b0fde2c6a425c937126619ba2f6c5ed0cdd211602c82309083065418c481984aa1fdc33643b38766210a40ac0f1161d2006052825e8feb111461447af8b121162279cac509e502b6056845f08c2210a1e7c991079d1d662e882548d2328c435689508a17142c1c945c981ea0b722a5c919103115060cb854080f701ec03a818889872c540c88d22888304241bfcb170f1e27ca16cc2d906d907262228732815b09bc136863104c2150c25286cb117602b425b8b1316360304417858903922c7440784db162a11f43728ac115561e1426180f5162e2ccc28d8099012e08043258255160a232c33f8593078a1104002837f0c060ad20e4cb1d04da09bc2a188bb16262c6c0608bcb10222b8441785890d961a4407a83570b3a2b7456b84a5096e02b43188261101e136c1e28b150eba1d643fa881111760304589882f04de1b2c4078b1517f2131c136854309c22c6c2c484c30d2203d440486311a3e152c5358a750f5e11540848c55039222fc42f828b0b26172412a47af81860314373454b902209bc3658b1b11760304589882f0b1216744078b150eba09b42a184e1018a2f2c348835710122b5c06186e701ea162441784550212315421b84450e660f24273854b0b961ebc2b08927073215bc54447f59666146c04c82010c96095458288650ac22c5c3f686048fcb162434847c9962e1f9c3f241a983522c6a072c0e512510ce66988b15193e257c19c47758262128a093c127052d10c63ba84308d33215c34c421b9102086c61347ab92122b3a3d4ce8b042e1f223d0cb150f2206223cfc35b077a0f921c9c52707251b6e36d81530c711e7609e88628b6703d4079841e8327064c34984ed0b651e6e06080c71029192640a883b0baa2eac324476b936e2ac23adcb130b122362262ca3f09891d2658a85990eb60e22224c2ab09b611220c4cb15030e2d040c447318ed22f7c0cd46fb8f1e2922343c9130d0d1be64f289c71656340458946f79656129236ac98f09f91b4651888fc8d9f2aec54646b59022202c205423383b22164119468d9e163ab43a98d0518b11a2e0ec82a9199e19a231fc1c50c7d1a1e55c8ac7178a)) (q (ReplayFast.packedGroup 6 0x16ec145810b05bd0d661378af083cb203c58e41c7958a14ac546417f81f606340c4416d92162faa04ec06b0cee0eda003c09d000e203c58e409d9a5e0c4c0058b151e7205fc6bf8b1702da001c056826f04da18c41308b1b1c6e030464f89070e3a34e414d8d770f4a1cac39b81c7101a204440487ff15c22b5c56e8ec9196207945f1895f04221c1c4db8ab9163a190422084a50dee261c2c9829709462bc472783b704aa0a8426d84d3013a396c6b480990ba6162c25f873900761acc7458ca106d60da437f8bc31c82395c6178e930d1a3d8c1b1850f078a2c1431e41c79c6e2c6c060817f02da001c056826f04da09840e3800704de07920e3cb15136e2ae42208f390c62214458e84a315e2071c0408913134a0d620e3cba70b26166c0e3844b109633920e3cd2f0626327c483871d1a720a6c6bb87a500161cac39b8d7f1962257c10887070c82261c58a8851136e2ae42208e4f1cb61ce45f182970b260edc6b486b3162e00ec37f89470a8e2c7476484c90392327c4838d2f0e3a34e414d8cb112be084438389b7157226cc6b486b300761bfc7208e57162a2fbc4288be3006e2c747858297174e164c0b782a1103a166c27385491642268468e8c2f18161d3c3af840d0e1a1c2c3048d450e4a1ca40e38b6d090a1042264c9b715721224597848519062a12193cf63064d110644a81d514860bea208cabf104107960dd8b1c813b2c4c0b68631136e2ae468181e517ea05b4003826f04da18c414b8ba7013a166c1458001112e210c50181090e52172422a440d9d2a3ab4760813b0e96320c7b1407d80fa01fc0b3407b80f60802205c98713a238e437f84e7188e1aca1dbc82b0eb10eb60f885da85c322242ed42058fca2c4a0bfc205136e05fc0038abd0f1e05b413782670c622c7442785f10b262e9c3378ae500b226a440784510cc62c5455f87d317c62bc414b8a030fc2225c432850915ae233a15fcc6d0ca10816003826f03762c720bfc17f163906ee26b84a282ff284c4db8007157a09bc228416f962615b44178589190905b658e800704de26dc25184d70946203c270815990b62c52045c80f09462c5435e8aea800f001c2388473108500c602c81090e8227fa003c2670c6200c44048ab9163a022c5098a15174e01640b6815900622024318808b142628545d3805904ce001c58e84df157205bc02c8ad1137a0bcc0438a0110861d04340416f888a1a220b6cb170cc60dfa0acc031101218c40458a13142a2e9c02c82bf1546001c133826f101a2c7426f88b1157227b43a3885f13e605fc03881bb010e210a045c031057e2a8c13780070c62099c13680ad137a1aac406880915ba2b8456880c1163a137c2538cb1057a1c7464f895f05860a6c4588e8b15723b247b18f391ad209840b689f314122814179808b056606ec418830b147a0df419c83fd02de015402e801f1c9e1c9c65882bd0e3a0b5c6ba872b193e257c161829b16e619041a9874506d22c7458d8e37130e0dac5e1868d1d2624f461788c51cae35fc0ac8e40811700c456889bd15720984318826704da09bc05686ab000e03044068809163a0afc0b68a0505e6282453789f31546137c4588593174e01643a38cc50d1205fc1d680430822017458d808b05c105be137826702dd06ee58e84df04de099c02c874702df1a2434084111086020c170416d9546137c2538b2b15ba1ffc4048811101a04240b6874310be061c418830b040a06ec2c9800508160bf458d416d8212137c2538b2b15ba1ffc40488110bca22541db89ff030e01644188ba706162fec0b6816f029e27843668b1b1662235446b8b0a881703d416ec06107a208020ddc10916561ae40b682dd13c2053c58d8b31110602642a581bb0aae0a2a15fc26f000e18c413380ad137a00c4406880915ae2b745688b1d09be129c5958ab915121324018863104ce09bc0038809163a137c15f8a13142a2e9c02c8747088a08c215fc9bd006220345688ab915120dcc13780070c62099c13680ad10122c7426f84a7165627944f1888f01ea0afc42f84410062099c136826f137a1aac003880d15a22c7426f88b11572098402c874710be05fc1d68231021210345028983198a02940218b98857f20c415f86790cee330420542bf906219e433b82bf08de102a264c4c9142628541318ba71096016450081090e820bba264ca0b13c62db444a884b02da164a205c933140a2c6c0b6834391120a5a15fc0a3126e27a4502810902da34445888234806326f4205826f16362c7400384df094e1aac6b4872719620af438e82d71aea1cac71b80c1193e257c161829b16e61cdc0568ad114223d8c79c826d04ce098455180310f1e1e5c3cc8a65162e35fc0f98641130e05641a182be806318c458d8b1d000e137c72786ab1ad21c9c65882bd0e3a0b5c6ba872b1c6e030464f895f05860a6c5b98737015a2b445088e8b15723ce44de826f04ce33642928031150a3b241fe89190c82261c72d873906d214fc58d89bd15722a143fb8b1d000e137c56880c1137a09bc1338631088a24d40e4893b099220744128cc70cd21ecc2bd82308a7f233c29f8807088a24d449d8cc7046114fe5498a991c9e3d8c37d8821162e35fc42a884700761acc61286ff1ce239045e18e570a7d102e2058ac710061e5c2258b1d000e137c13782670c62) (ReplayFast.packedGroup 6 0x11c4421402b8c62099c13680810056393c58e8cb1057a1c7416b800b193e257c161829b1aee1cac42887031e72158c4de8f6300fe090c2068359162e35fc3d282df19620af438e8c9f12be0b0c14d82d71aee18c404089bd00562144381807f04860d643d28d7f162e1034133826d1c9e2c74005872b1e722b140c3854d0146027c3e684ef0b4219dc2c987b3000a0eac50381090d861d043d68d2f04221c1c32083530e8a05041848b1d056e134c11842df9416280c50987b302120bf43a0859305421f1c3d6821109de365438382df0c820d4c11c8b21086a0ccc1db8b1a866735a435986ff13a2396c1b5833313622c6a199c5471e36393c0038e9f015a3c2c76482891cae390471b4309888a0d5c1e28423085a2c120a0c2bd0e3a257c161829b0e0e066c7b180071d3e02b45708403156235a411c803b0d661bfc4e8836b0a8e0c24727895f185e24b472b86091c82347471c801502810c261848ae10c6231a44c0879912f213ec58d430998163aac2ab4243810200ac2708a3d046200ac5db84e100fe18c4133826d01022c744288703137a09bc5028a1514261ecc2ca88df00b22c5c6668445094e287c34480af010e0b9c42180710f5a2c6c0e4816f097e180a118cabb158a131458e863104de129c5958187014613bc09a8b1a830f001c1338308826b0c2c2b0883515ae25f203fcad1010100ae65882bd0e3a0b5c00588a51aee1cac6988b151e7202044de80071d3e02b4137826d04ce098406280c301822b442bc8c9f06723d8c4af8d7312f600ac03f8b131a3a06541a88b7f0c820d4c0c38b171afe1ad44e88b1d1c9e0efc22284df02fe396c1fc8231167a1ce44a3805916362cac2a381c906da1d3412180dd01c600ec0358d690c1224b462d8c0b1d923aac4d8853f026901de03e80770f59090e31885950b261fdc4c589db0ce20a5a0c3c631109e237c55d802b01022b4458a89bd015a09bc136826704c22c7422284df04622cf402c8b1b1656264c1b6867915be164a03fc02b01022b4458a89bd015a09bc13682670c62098458e844509be2174254823100b201fc55d884f11be264c33c8b1b0f660d641b68a050d7e0e9203fc007162a0d5c26f844504de09b41338b1703ea061c3d6807f077a2e44173804a83eb0d5c58a84df088a01c407d8843010e2e441f483ed077a345402a852f0665012e6888b8680572c5401584df163900ae65882bd0e3a0b5c4528d7701820ce46b9897b00161cac71b8737163602644af80c50102030c2bc8f63193e2b446988b151e7226f40038e9f015a09bc318844b162634740ca835116fe19044c383a7136226142538825165614fc745857b01020314061857901822c6c3188cb1057a229419c871d05ae35dc6b9897b013238dc2258b13193e34746988b15032a0d445bf8641074e26c413784a7097e13544af802b154235a418c80951c8234c458e8b1b1c6e257c64f8cb1178e012c33b859104aa18243fb88df1afd012e58d8c4d185e393c72b402b95c226f42c580c1130a105404c895f04de099c318896f005618843fe88450fb500ae5708415162a2c4c0ca8d1d000e0d5c0608c9f1a6226f4137826704c2060c2428403162e35fc14f8491038e1ad44218447009639040438c39178e0f8c12183e90c1200ac0fa8d688b172d3c45a89ae8af7152c18c8e41167639745e187391d56151c2ab456d9a622c545898d1d1081155e3a981348a9718bc035453f95c22a7c484888d128a26ba293c2b305220ef41738b910bea1afc58b43a79c6e261c58a8631015a001c74f8f39057a22940608ad10672031406185791ec61c7416b8d771ae625ec04c800b0e561cdc10b844b1626065468e83571636257c78d8c9f1a62158c785826f1d92129c5958b1d088a07242118825074e3a2c1fb8319105614963fd806a8993164c1db444b963620bc2c4842b03922c72208c4f916522a4c54843bf962a2c7426f826f04ce344458a8b1d09be005c00d80551a2a14bc50f43b395c226742a789c30dda100a115cb170a56313c11543a589c2164c193435991be1ecc5dc4327963a09bc1338631088a21144c943098ece0eca17ec6c7162e052c33487b30b762b144f442df8d861c0c2dd8ac513d2284c3d985950bc22f9a0f2c5e109dd042e2938a3481032c7413784a309ae09bc2528b2b0946136c2698359136e3ce40f28b1504da099c31882df03ca2c5442881e506b2020458d898513622b844db8b1504de09b4133863104c225e4222891d0fa22cbc262814118f2121414f838b077e042c184884301ea274c02c8abf05d6094c47c832e85bf214438182df19161bcc2d0859b162e31542dd814b08210b7e05681e5162a103469783130182327c483871d1a720a6c6bb8cb112be08446b9897b00161cac3188b1b000e11143998ec91e3626dc2b18e9f1e1609bc136842905be0d5c21180b908960c847278e63064e284c17e8bf703c50c9e10b88510e0638dc58d816f052e164c46f84f1076e35fc12a8d69074a361c3ff8c831d160c9a225c00706ae1114056826d04c22e441c8838f07d20db4060863110a21c0c2228595052e164c02c83b7065e180c31e4411958a31da206ca150d7a078a1b6c9b711120bf45ca80f516610b7e0038445018a210c183836d05d6108c1c68b9081030304040410b90a227a40f18ac50d86))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7416b8cb112be0b0c14d8d7700560bcc02082610c62099c136826f015a001c06280c3010200fc0698059163a11145c282111ae625ec697868909a6136c2708e4f0b3613144db8f3900161cac42887030652042436386c30d7a1ca43d68b171afe0a2c383864106a604d400281cb03a60eac4f28a3913c21b343a28aa301ea0c2c03083090456050209ac2970b260792069c4c5136e214438182f30cda052c3d980d309c228f458e830b088a27940e58297056611b405189b7094615e4275804906e60ef41f040d38e06052c3d9866d136e0bcc51081090d8e1af43d68b170b2a072c0e98b8f13ca278418580f50d9a1d7411c835700f100fe58e8abb162e00ac4fb89f113f62b1402084c5015a26dc040863110a21c0c179800704de09b41338261088a05d402c859b065e12140d680a3013e13bc33b8357026a0bcc56283e313e22aec4db8b2b01a60acc2938a47007e2c6c518869a81a7164c069830b144e2c6a09ac1f503960a5c159834d16362bdc09a41f590a2279451c89e11546295c07a847d04020cd403c41ad800e23fa0bac02b158a0104318885105e6001c3e688fe81a72c5c17981cb172e277c03b80f500f1022e42887030f2e12140b5859b0b6e052c03f408180562c74449863104ce09b405680070082031406180c10002210c04081a5036606b44df80d301ae0bcc137808b15a206ea045cb1d088a1314428817510221ffc56b808b09e219dc12a8b1a81172c7438187b3052e1af416d8b1d03ea016415b856106162a242bc808a85b719b402c868906520c1452b8bbe82eb2c7422284c510a21c0c0ba82db0cee19f433d85930f660acc16f8479157615e422842df962e067447f809f0f9a0164197834d1636176c5168a2708210b6e277866d01461cec39a88ff158a067436d8a2082eb2c7422284c510a2208441a882702ea01643448b8509c2045c0ce82db0cfa164c208876106090b6e27780a311fd05d633685950cfa1af40ba8410856f1af40ba41f58d7a2c743448329060a1d842b04175947a1d843aa4081834a26fc428870305e6202c3fc878f162e02043c788510afa1f3402c8d088103224c58e8445010201643368595056607d402481a681032c7422287030d122e140ba808109e2095458d41f589be05d2040c4e10f66020414b417589c219dc2c987b301030c1444e817514b2277a03fc6bd144101ee07a8a971a6d01e65c883ed077a2bb41978a471a69019622183e71721010658e8b1509be01944478041162e02b44db800704de09b41338261088a203c59e808300fe2cac1ab884313ca28e403680711546344416e8061000a149c040406786e60d6c033406580822c5c0608c9f120e22946be8d31062635dc6c5887f015a07d42a78c3d1776190458a8b1d1c6e261c58d8f3900161cac1a98563000e3a7c7858cb112be01943ff8ae1056e0c9c4c48ec91ec615b474580c50186203c10b8ab319a501960208b170f1e07d43628abb109e18e4051854f16262c5458e826704de137c261829f00560bcc58a8b1d09be26dc003826f04da099c13080c501860c1c2228c19191a17ec2fa84f31a4a0194148807900f507d669883130016030448388a51aee1cac0208b171afa362c43f8cb106722eec320835303ea2c7406180c5031e2c520facb1b00822c5c00380ad06ae3d8c58e84451c9e18c442788df1afa158c58a802b05e63a7c785826f04ce3ce440784df170a12a45688331167a01646638f1b1466264c05185eb1c6e19e41f0898700d6029472d8d6917ca1ce435986ff1c82251c72b854703ea2c042b985950512224c0e58ec916ea0a2a0fac2b3077905fe37589c282471dc439840fb8af2320a020c041136e2c5401582f3000e09bc13682670c622c74222817f082e0bf412f80a509be2e142548059077a0fb407d83d10f5a213c09183b282ff2c7401582f302fd069e1ab81a682ff001c2228b1504de099c40784df199a0d5c0fa8b91084606242168196808300ac0208b15163a001c295826704de2c4c0bf82f3088a0dbc5c8804f163a2c54674880105210ade06280c3031f15e44074041963a09bc02080ab95a206ea020c26704de2c545898b1d02fe26dc01582f3000e01043c28aa1064e1dac69281c706e627ec58e8b15088a097c02785fb0cbe3452020cf1b1ec6099c1378b1516262c740bf8e4f1a620c4c0ca8d1d05b634e46198d7719620af461e8d7312f6002c39580ad0ac6001c74f8f0b07fa19041a980410ffe2b8479c8ec9163638dc0608989130e327c745895f0ada32da020c267163a001c58a84df199a2c4c674826f02fe00ac1798261056e111417e8b3d04be135405280ab008212fc5828291031e0fca15bcb15162632c4133826f163a05fc67483f91e72030464f895f0ada393c6988313162a2c4c0ca8d1d05b634e46198d77057a30f46b9897b07fa19044e88e5b128e002c39583530e723b2478d8f63015a158c0038e9f056e316c34182df12590c9e26f80ad0c621ffc58d80c1167a072459588e70a490bf6222841717210b7e6bf8242856f34c4189800b162a2c4c0ca8d1d05b634e46198d770e560af461e8d7312f60ff43208353000e3a7c0568f0b1d92030471b8c9f130e1ea44af856c848735a401d86088463276c14b40818b260c9a03fc02b03ba28542c9832680570304040802b08e6) (q (ReplayFast.packedGroup 6 0x12fc0168071108500b60b78abb00ce1b840c486c713d22804016822d000620942c38abf013207dc0f286d4805b285c3d982a10bce00b42538b13097e12d466683750522344405c8b25143e0cac11f834500860b042bb82c5030d00b636d819f0cc5009e008844f000e1ccc745826f015201d41738087015a08ac7858e9f04da0984133863113b602744af84a71e72085c4de85631e36113c06288430af232c4038806d1ec602cc58b87ad0ad2012c026842707ce0d1415a802d004d01363d68b17047a08dc6668c9f1c6e08542bb8ec912d6013210ac9070e3a0b5c0058d691aea1cac161829b16e61cdc58b8d7f0f5a33340f9803b046e08f43208577130e346c1fb859f173908162c085b4831306240a782dc833f016447041878a420f4a0b7cb170f5a33342b48603143e02e60148aed00da09aa059c06915762a343708a9315322cc416e846516f902a603a8087137a02b4008844f04de09b413388110ffe2b84060884300e201b42538b8901522b1452b8abb0d0a2c5c3d68187079a108c46580b904622c6c0cf84b5078a2c12054c26f15c22e2425380c115ae004411287ff1022202440682e705e608ac056844f04da09841338631040a09bc5c484a7018208ac0568011089e09b413082670c620f2c21188cb07960b9c17983c51636276c04e80b301320e8c12a80a905b902ce0fd836d040602cc0b782150f920a5c15087eb0c0a0f420b7cb17009614c411b89e90aee28540b742058d0a2c6c39989db013a0d5c21183c5017208d450a8a0513d21afc1024235846a284c1b689e907460b7211ac9db033e12d40a44231972a222458d420580962c5a0a4c593052e193c04c815b0292080c58287b8833f2c4c102819f09cd02a613189e880eb0044227826f015a09b41308631015201d411a83bb0472030442782a30ffe108c5c488cb00921a241de805907222c6c15988e106da08c2151c075047202a411a83bb04c209bc133806909ee2b144de8011089e09b469285a509e6108c1c8838d00921b5211cc0a9158a01d4130826f04ce01a427b89bd15c22a144b48010846b0984137826700ea01a405484f7158a26f4008823515c225a45424235846a3a2c759826f04ce3d8c11580ad1e16004422780071d3e18c476480c106ae2c6c71b8cb11722241c42785f51afa1c7408486c70d7e0b5c45282ef0672002c6bb80591ae61c1c39588e112f619045808737130e07d41b48e4f0e9a396c3af8e7117863aac760813b1e721d2a11ac683046901d60548011089e001c58b8b4b047203040548b17169602b4008844f04de09b413082670c620eec151802100ea2c6c4158b89013a2e0c4ed42a3800e00442278b170092069a11cc35707c108d60568a9f018209bc31887ff17122fa41268b1a80eb2c5c00c823900ea08d2054c357000e004422783d901460f8c02780a9105e2c4c41587f704de099c1f482a3089e0dd40248290854717f420281090f4102a606080c5015202b4008844f000e09bc136826104ce18c415182b704de2e2215bc0ad153e03044de863117d2093458d42a386ae0f8c5c48357137a113c2bc8b1b0e66276c04e82a300d2267455d89690dc2108c1c8838d00921b52151c44f00922c5c1f483bd15fa15a403ac07504020e6c101424d932222343e289db02f20a5a054c011089e26f4056826f0c621ffc1128ad70182129c59580a916361ccc12640a995c20044227800706ae108c1f1838d015109364ed8a9f111a32a2054c26f15c2129c008844f084602e400383e30152232c59580c10ffe2044404880d04ce1a14056826d04c218c41c0839107d62c6c4ed809d0daa07ec31e80f5040a12d42bb84c3160a09344b0422b95a209bc26b84a2841f26dc4d941f58e72393c72d41e5911e1a4a0eec9070c15072e4448a130fe106b65968c1082eb0bcc3de415f9a7230ca0a9c627192e0a2a0a5c0d101aa03643cb86b6828326f423389e8826b13843ba4127936e3362069cb27142e0f4a045c15302be13ba040c5930a0101fe15182ab164d01a60e2878f04f101866c58da0809b2c6c4c28b131582206c2c487f30d5222243d181270cb1010642c831c807f013403483de8057114458e401184de004456881bb16390046040804110a2030406180c500560bcc00380ad04de18c4262803f00222cac03f81cb03ba2c7425284a70af2138426f80610116033c015863104de001c17980410182020401f801100fe074c7328e4f193e241c38e82d7001632c44af82c3053635dc39589b716562c7425384e106c21e9426f82111afe1c1c32083530e8a099c13681dd15d604243d68b171a5e018426984db018a030c2528579171e001479c8357172201a40a0830881171f44145859b0dbe083c045830b0cd9022e4db836101d2018414585a1061a176449085f70b9e03e40458b9715120ea44ef856b061e187c58d407f96562144381807f0cee164c35e8a2109c2129a03fc8510e0613bc33680590b362c74222868909c2018414581350bc201fa030c9b706f21b0c4e58a08802300fc05689b701020304020863110a21c0c06180c500560bcc003826f04da099c13080d30b362c74242844500c207744fa8a150f660c442c981350db617e4277886d0516248405189cf053e210c1838c190022071c54483a90ffe108c2b588cb0f8901860608c9f120e) (ReplayFast.packedGroup 6 0x1464149842d0d9105a6092886282cf000465f416188ce05820b1c667103d05860e1810a829b23943284149946233520a1c7e7047e2c5a085c35b021504de0fa8e37130d043600d82e70f3d040e25d80f303f602640d440f789a6337a05cc341067d02d6201847881672c7422282fe815316642dc409d957a1b62043c8b5165d01f61af83e9172101e658e82eb0d1101de0518ac50c7101d658a8d2f0cd6057a038ccef0b3901b609b8b4c80d3232c20d4067923a1712027cb1301da01f4100404d9636036c2c381930d26046432d4027968a05dc1a189e48023005c00f805c800f121423e400184de00040268af1094a2cac0278851018202b4008826d04c2001c3728b1b0606113c399858909ce11642c9809906d9001e008844f00022c6c399822b009a09bc578804f10a2030413082670c6226dc0348631015a08ac060800116262c6c13784a51656004422780070e66012c25f84a309a6136c0268af1009e21441368261004e202c3fe86f30de2276c1ab806710862f84073810900da16340b4807101c603a433b814904aa0f1403285c712d205d2038c44f14421ecc07b81e315da010c179832e80db2c6c4ed89b70c9a14a43d1842b0cc2164c3d980990b2e2cc44f140278182327c483871d05ae32c44af82c3053635dc02782111ae625ec005872b00022c4c71b87370c6202b41158b1b04de12945958011089e001c399804b07fa19044c381f5136e12fc68e84a309a6136c0268af11e7234bc4288e9f04da098410b835719060dd4033884317c2039c084855d0da6393c03c85991cb60bcc1738321140e280c5cc8e630f662aec12c81b11ce235fc12181690a8e16343a68ad300da009c38a4069962e31e43638abb00d21ff44ed847680db302c2a2406785d60b345c88065072a0e5c618404f8002203a026c001101e2c52025c8e7013900f610886b2804b14ac012402d89ca148a013cc9f12be1ad2012c35b184d000658d8027015a0004008844f04da0984060802c8003030401e8985004e02b457089bd09be2c5424f800104de09840088631133e269c0128aa10f0a33e42a5882b009620b451388cf0cf624740a14025807a189438e82d70016009c0568ae1137a137c6978d39053635dc39580250f4a31c41a98d7f162e07cc6b480111c9e257c64f8d1d1e722c54000822b089e001c06180c512d2105c4b5840f191215e46588b2f13a212144d781f51cb631a40ce8aa3128e3a2c6768547178623bc086819b048624b201ec03d018200442278007004e1ccc02787fd0002137c58a87d11016030c06285791ec60094130826d015a08ac016826f04ce127c03b8f3909b6327c483871d05ae002c4af8cb105860a6c6bb872b0f4a35fc62387070c820d4c7648b170ac63c6c7858e9f0cba159c745804d042e0d5c2c68e370792261c1fb85cb00cd013e01384df162a2144008844f0182001c24f84d309b6098413680ad045600b4062802509c209bc133806d162a214403b8b13162e113c06f800501d2284c18487ad021201c42ae86d31442078c1838059158a0bcc02785ab065e12f40b1406d8b5e00f2033cd69191100f6008844f0182009c399849f04c209b405689bd005a09bc318804b004a2c5c01d80c3018a15e47b1826104da02b40038011089e08ac01380c1005a09bc133849f00ee3ce43998c9f120e1c7416b800b12be32c4161829b1aee1cac3d28d7f188e1c1c32083531d923c6c7858e9f1ad2322420581f5007a285465085631c9e396c73885470512395c7208e368097239c04e8d0f179a012a01ec02504c209b405680070022113c4de8027018200b41378267093e01dc39980c3018a15e426984db16262c5c318804d0b1a193432887ff0ff2026401e816701ea01b45288843060e2a8c54f8083084607fc1d88237085a0b1201ec03d029a080c59881fb0ad22a2c0e382e706e60fc421180b51609013658980c502c21a6c0368843060e0bac21181a717220f1421683eb0355012e550882b13be193407a8bc8805b1384518858909be2c5439988510dca139c22c83030b2602641b64001804a2c5c013826d04ce000426d84d3005a2c6c013849f0002009458b8011089e001c137826d04c2099c4d882f300962c6c4418a310bad012e03b8843082e01b403c402d908601c418487ac804b009442780c1018a030c1158abb04c209bc1338069004e13844de8011089e001c31884df093e15e458a83570d8e0d842118a031412232c1798a150bea164c0168261137a09b400081b3108632740368391166100b601685eb0aaa1f4c3398599071e0e443eb823f0c7900b655d8b1506c21b1c5048a150b26322c42787d115e6305407a8c1d02b606a2012c22b15762b84130826f04ce01a40038067004e13844de8011089e137c24f8b150d8e280c50482f3018600b427b857907c6013c0128029080211f44ca8a470d3500b658a86c7109a2b84034802d133a273c4e489cd123a259c4ad891b10da1a3c3e88103062d009e0618026805b01a43674027963609bc0138a33094d009e0548075010e26f40568011089e18c40138a9f17d222340bc8843005a1fe4060824c805b26f414f847318d22b3c577892b121a24941028970804f265c13784a7015201d4173808705e626f41158011089e09b413082670c621ccc01387f70ff220ac4178b13096a))) (q (q (ReplayFast.packedGroup 6 0x2d4a103c95f057907e665886e9065d078e74f8c0883a32c0458d41bd96422c720d5c0c705bd068e09e8b1508fa04bc589407583ba01d468e41058476341a081cd2f045503be17b80c79c9e395a056c2c50a4206f2044c12f050609f202ec0a106ba068a004c0ad020a0024589812f0c5a26dc0f1800106ae265c30a81671636232c2168427040e0174103899703c60d5c0b38445000219d40048b130c2a10740e88371136e04bc08280ad0f0a20ac34380ef084e10b446583571626111405080850112031c1c882a317220f7c4ca869b05ce14845d240ef8206074422281e300020d5c33a8009162626dc20e8687132e20ac3c2820702ce232c58d8615025e02b414c833319f21fec0778851031206ac2e685cb184e091432541ab90561e144288189119e100c2e684fb10fa240c61340ef962604bc58a84df0552015c077821b04f9040e19181cd0cce2c54108857080bb16f41ba81f9036a329428d87cb0356017404c8103162a001400d88250ab219dc42d8296848b0a8c4ca420780120a0c58941e380122c4c09781e3050609d20f1c009162604bc06280c302c506f6122849d0a21041629882ab09b6111a078c4e1094d00260de83710012307c4bb851b036a265c1ab80ad088a1184333884306661074212827b1636185c465842d084e16243f9864b0cfe026405b84a709b6134c58281fd03fe03c454e83bd020906f60568371183e25dc2524105852214841314009932e0d5c1b88445107604144de845708c2210c20e84251636232c2c480c70cce25dc14c861706261fcc2e581bd1636162415d83c30ab2100c27d828b10fa164c35e80091456286434781a503c506f63ce8b14820b265c41d8371015a2c6c0e48589094a25dc04280990855002635e85611412002450d88e2818f021404c842a8183137c51240ad89762e3459584b716362c4c0de80c5018e030406181c906e20d5c3738977039a02b43cd88db11ce02642e88207162620ec58d85890ab22b0407a86a708aa041414b810909da13440f14207962a137c15487b7199a0c5c23d847f076102b60de80c506e2073406189770dce12ec5898b1b018216240e480c7015a12dc2588b8d088a146c075820704f20a5413f842b0c9a128c04c867f09b607f45828305058a0ad2135cb1b0b12160c13541bd888a10740de877706ae32fa0dec4bb16262c6c5958445036a265c2c4837106ae146c60f8977084a09ec213842b01321e7458a841f0f6212dc2588b2b171a16cc25181bd03f909ae58d84fb04d60a2a199c14700a507460e8856e865f30b447a82b6806b2c5409e894b006a0f1a151c58d163507761518c3317822be40ee42b5884e0ad2195c889172d0c5e18b8b14864f315c5b082d704bb00ec12e431d9962257c308401b888a006c17381a6862f0fb41f48540862710bc46588da862330ac49182bc836306c458e430f9546146c28e895683630b9c0d8430d824232420c6c191031a1fd2184c9a5198d060635481810d2d0c1e18283490ad10c1619f86028607088c65042ff90761d6a12ecd7d1855092e58d8589130a1962123cb171afe00ec6c38cbc84832b7412582470482097427c820e85270a4c6198bc115f215fa115c22b1a722f0403a8d1d0afd08b600582c90e561e9411642fd936e1042161c22b05850bde7398bc285df39cc60542df9ce6151a16ec9d11cb907d64c381f485b7367c32042d79b3e3042169c3131aed0b3616b8d7485930b5c6bb400b85ae002a160c59f0c850af62cf86b2856f167c6b942a3920e186a14dc9070e390a4e15e861a85132cac27084ac83131e040c4419f8ef6067a137c0d10bbd01f606c853680f7244c03e401d8d4a01ea008c01d0021019e314806684d70f3c58d426786b6142a131c5130935098602c81d90cd905de4878176829727040a5423d937a18fa11cc8b31222122211ac9b719ed08b661b82f684570af438e4215962e35fc01d806083272c5c6be864700c104462f88ac3164904360868909163a14f4000410d821a0a7c4848373163a111429e80c3018a108c1d08c8c821f0a0c21c410d963a085409789710532242453f8bd306e6111429e810d0846031c06188cb0af2129459584bb163608c41268581111a0a545548ad313ca044408781c3032609e440781d90711073e2f181ce842b24245898373163a14f4222810d19c2108c4658a5314f603140618afb1636162458e8a7f17a608b458d864915f622341c38b170a1a0dcc487890d1506070c1c980c5018615e458d8589163a29c453f822b070e2c5c0e18b070a1a03140618b1d1636111414f8b351086323417582d3031e2c5442b8859077208544b086dd01ea012412887050abd08ae4b88111021e063c56c8b15070a21643498749116e08aa116c871081222345188413107225c40bc89c70d2604440c784ed162a0a5c3a488f710c21422115ca43052d08964828a9f111a24ba10acb150d8e138426b8c1484231b9437a881f1625080e3618550839f32b434e410d86de18da04dc02102190226044809b06ca073c52a41fb86de0e4a0fbcaa1136e01ac14b8bcd137507ce2c487a283cb0b244c08958816f08ec1f680b6838f2e0c27341b1963a0d0419841a98c66188c138419f85161a8434c402d856200b20cecba904b21dc460941898de22cda0c3c0bb162905de3ca8bea82df) (ReplayFast.packedGroup 6 0x1b1c2418437093616644ea87b3083e179c14a882f040209e43f5820d0879126e2a18abb0d8106962aa86d7051606943de44898b26286c2444493993e32c418e83108923210c03642b189ba0ac21ffce9f1c820bbc0778e57075630bc43583ff0379048e6b48c2f18d6007c00c8122891b2c5c15481b50fa90fe615483f8891330fc2c9424f802e093c1a3447d993e11f210cc20d04322a9a04ec09d162d11f64af832488f30dc4421834285bf20540de40b3963a138c02b80b28247048c16f43278c2e1f3c59443259ad2346c0ee8d7116260b04192832687f739041b7432796c20fec6b4832716c216441ae446b852a1f1201fcb17189a0d1c290803e846f08dc67343d795722ce443b879908b10f5658e8445162e137c5c28a1f07ae0f5401087e888cb35a4193844b1c820ee2231cd69185e24b400b8c130c1104de74f8217193e0a6c6b4842f1c6e11d41668d1b03ba2dcc61b81371d160da43a68e4f16f632c416082c510d60cf43b68b13162e35f415e844b089a3a4c3878c8f1d4e0cb46294459934a244c4564451985e31ac00f801902463012226ce371636393c58e82f904b2088c3b48771182632845d642f99962393c65782f88897393c16b88a30a2d111e06288430cce163a221c4df027a150a131c443012a0fb41ab888f04c5110e28d809507da0d5c1d844299c9e2dec16b840b1c8210a41df42f59b26365432288a70fda0bd218ac315042e0cb221cc1bd068e0924673425d9ad2315c12e443589be1174409407b85ce01ea218cc0510a5045e58b878f162a2c5c4268116885f0b341c944299cae145a0efcb170aaa077a208ce371c8210421ccc975116622d40ef42898b12139c659827883fb2c5458b88590d8e10dc2cc847682b7164c14b815b0ca105ce58a8b1710b215543638abb1636160c1cc842f162a155458e8b1b0b060e642c48357197e1ddc2228371162e21643638abb0a3604c40a389770e9221d40478657014618ec3c9845b09f6100c43e817305e6069436e868f0eae1c240404173962e2164363843d0aaa0e6455d842913d20a240b9889b03f910be2ac86cb086e10a42cc847708b606942eb400980122c7220dce8b0745104e64783a6882331ac4af81ce85f3327c17c403d9c8200f2206c61d0cc900f67278e5700790ee674f8e9306de0ee20fec1fd0caa0a542d942f99ad2214c00f801717ca0be2162c493058a007c00b8be516c10b6e64f82da87e7327c65883f2807b35a464f851712be00f217cc95f05f10c7664f831c84570b5411543df9a3a2c4c6be83df162d102e0d58938880b00ec6b48c631962081a16dccb112be00f212eccbd04ba0b6a200c62315c21f7a1f2c2970c5617a430c883d08dd0f7e1ef83e487733a9c1dc43fd828a11aa1fcc147018a13a211dc23b0b4d0f9669783e51629081e64f820687ef26dc4ce43f392be0be21f8cb17007635fc6b48c9f040e2ea21f4cf0b07550f966578b7717510f7e2c88ba887bb293c622856307490e8e74983c886a305144bb884300b9050664187b3028104ae1d1812b06a223d416043d195761b1c23b43cf8cee09521e5c6e307950f3614a841e85d30a0c174412b82560e8a1e5c4c105150f2610b83b2874735f46c38b1716c2328c1934075853601d21aac13b06ce0d54622838f1e620e8c18d43c392361bba169c2d30f490efe72082ef06de0eaa1ddcea718420ee6649833d074d04564d28114876f1394157844c82bf057c0ee43b38e9e30841d5415f9246057a149c29312460b0a1d2c77307490eae3af813b074f1db45c983a5871e3cc418d83a38c1a0c1a196cebd06590d561aa876e874328343b7439b941a3c8a1cbcead1d850e5675587508017002c396439380161caa1c7cf630e2d0d3e7b1871a860f3d8c38c403f807e2c5a158c5310561075e1a78b16817318740eb402181720c1a00dc021003506060c08b12831321440c4405d83720172160c2b7058105be25f816e80cf1e2403342b783ba0ada161c2c318650e366358e92871300041a14385800214f2158c2b1088d0de63eb8c1c843b015c10e435d8ed21dc41ae43458c2a038c1a2436f9d3e0dba04fc2f11e3500fe04f803f0fd10dbe38f80c71d550bbe74f82170e99031e06382ee86d7027c1f683dc81f336540a18d92803f008400f81bc81b7036c06e81d0803303a407c81d0802f005c00c81bc86cb2424545435f89462e242a189bd03950d76588819a83c738dc635861305dd04660f18a4c822704640898692869f1f641a7435b8a3e140a1acc08d0f050d0e222841c8097185458e8b1b027a137c0e483431712012c4cb435380b204243a0818486a3315c09543498ff62e243f74069930a01a21a2c0e909910d0e09e8862856b35fc15a8b16867f1f5c19f4341995631aa19fc5bf052d0ce64468c7c81df390407742b5985a0ad216cc46305b103be16e80ee866b28c4125432f81ba038c07c81f6862736ac0004305958a15942d541039a5e2c540818611065d0bde08181f99a5e2c546588c9f12be18440fc42df962e35fc01d8c40858b250c17b42b59b0e04ae01d8b60802735a4193400f8026003c095816284ff0ef41ab83e484f7105c7644193832635a45b940d189be024a03ec0d501a21efc03e4263963612cc4658a9a848b0764427827084570d54790843084372aec24642118132)) (q (ReplayFast.packedGroup 6 0x11c4001802918e900c63638abb0e7e1cf44708a2080532c543638d2f00522aec2228003009a26f401882b3142a00ba018ce4f00523a7c10b8e8b1c6e327c14d8d69085e0b34011802b009a000c27b80bf12f61cdc1b1836b0036066c18e825d03ea0da43a68cb108ba3c2c4af8f390ac63c6c0188d1d063203bc435833d0eda00b4141402f804a2bac4f58048805b38dc18c8e411cae085c2b18f1b1636152462f8ca1185e3a4c7538c9317263cc444881e31e1e0cb43878853180a0c4c199815701f500a6015878f1576008c30a804d00062c6c222816f06c600b442786150be219bc4de850f0d8e11045f18b25022208fc1a18b53008a02642bc8029065228543d98593011609544d48abe805b2c5426a8b15005a137c0928ce90a1e00bc1a183c5160a2d4c02280950af200a41ac8032805f17c442783090506023462f4003963a2c6c0e482171afa2c5c026845d1e1626f41b1850f1d1600ac4af8f390ac63c6c0118e37193e0a6c6b4842f059a13dc55d809b162a34c40ca812509be057c5c484a71ae22dcc6c3873719620c74249825d03ea0da40018e9f0e9a00bc7458e37193e0a6c6b4842f059a2c6c011802b009a26f40e484f701362c54698815f16e61cdc6b88195063a09740fa8369042e0d8c58b8abb09be04945c484a700063a7c3a68cb109aa1e3c4278d7d08ba3c2c4af8f390ac63c6c3e480311a3a15b472080ef10d60cf43b6808f024a11140b783630626059c2ff83b7054a109c2bb8c4904ae32d2047ccaf18d63a4c7538c9317263cc444881e31e1e0cb417c870e805f364c5a98c630132023c72080ef0f5e15e44358d1d067a18243b68c6b1d263a9c6498b931e6222440f18f0f065a1c3c61a8283062608040aa802e80072c5426f8023024a2c5c3c7884f0a1e18541bf8171013a0424001811305da2d4c047857900ae06140a8814f0401044e0898b1480072c6c00180dd13b62094447829501321b5204dcb170f1e2aec222884f0a1e185440285fd12c2028c2f388ff013627ac3d98003104a0944108404d990600ac51b8ac500462c7404984e1162e1e3c42789b7163603440e48b15022e155436381310fa2282423b86cb110601320c3ce931d4e0e5c64983670e1e0cb411541118472188c36380870f1a044411f8b530132288c14587bf10da0a0c00e4161985e036c2314113832201540c240dd81be044c5d340bf92be32c464f8d7105260bda015cb1d0046058464a8a37158a03744db83630a1e2d9c30c833703b204bc1418b1b16de034437b8b1515e207246418b170d8e00ac05f8003104a013404c888f111a1b5205fcb170d8e2b141b08555052e11dc05f88e10f2629a421e859b0f4e1fac07a8aa6823b2c6c00188251052047404c888f0da904565f18115030d08364d2881c81bb0a0c06e80e3038e2884270809283ff2c6c52988b5130a1624569888d1462276c20687b30dae1efc35185b0838f1af435f8187962a2fcc58b415989c2137c0ac4173962620bc58d89851462162466586d682bb11c42398843083904de589882f1636294c09b8187163904de5898a310b12103466d841e821738dc22580c680bb2c6c4c28b130c2e07cc4ed87b3146216245c5810c80472c74011810b06c62c4c4178b1b0b1211140e481c7085619fc05b815d00ba04da0aecb150132111409e82a9010a03ec02b853882a715a40ff410b963a008c1b1817302a6119c0854153962e213c3c78b13105e2c6c51885891576121c018cabb0a9e26dc42786150f1e20bc58d8a310b1211140e481c7085607cc4ed867d0cf6164c04c815d0f660cac268836d05f628145318a67153227a447986fb05fa2c54376838504b600c44d389b102a507b664f8b8083c73c6c2b188a8839f346c6b48cb10579067668d8b131c6e2c6c603885304461da4650418f934224f428489e8830332c468d8b131ad2327c15e844c8047008c58e415b9ad2346c6be82bd162e2c4c0ce8c048047056c011853d018603140c7415b804636ac0b981371e162c4c58a8b171afa327c4af8cb1064a0a6c6b482cd1a3607745b98c371c6e390416e8d2f0cd6073c0f18c6b0bc63b24217873703ea06ac58d81c90a7a085c0b086c70c32030c062874f1e3615e43af85630eda113474a8c2102762e4c798813502323c3c78f8f2d1e72224209bc53d1906030c0628578826b2c5c55d89b710b22c4c5188589088217c45f1843d02b62ef409a818080472c74011813700462c6c02e4137962a21a41fc80c301f504361068b1280bb185c4c2850f162628c42c48c8308e211cc1a88843087607b402e841f013203ec35481ff00a6181c0404023963a0b6458a8d3102c2111458989b7162e2aec08685631e3604f426f8617163626144af8dab02e63c2c2c48f3909461c042388843087609140f6802313b61ecc09b8abb136e185c58d8985146216244d289130be20c245c282f3140a250435f815c85b30694589410d963604345298a9f12ea22cc45a8b22800f2b842c1800683ff2c340ff80f50799083604086a9083d07ee3888e8b0812120a0d2cb170dc62c6c2c18403130a06920b9cb1d0f3a05cc1c38b1682e72c741068173028a11e20b9cb13041a051422e8b1d0a1a07ec1c382d9108605ca241cb1b14a62b2c27d420d96262c7458d8a310b122c5458988590a1a11742528af1136e) (ReplayFast.packedGroup 6 0x3a403440b991ce255409e84df052a0d2204ecb1b163a2c5c3bf89bd154207241a1861901372aec58b88e701362c5405d8b4910b21b1c097809c813704f426f8b8901361fba035cdab1c6e0a6c16182c9072611d415b897b186e07d47648d7f056a390416e81ab077e31ac307830d1a5d01a63bf806880cb137c37c4003963a000c0328ae10709000e0018b1b00d602e41c3832e817302e41c3806a817301940358b1b0006033405d8b1510d2186453b895514c6031406180b8819b01ac5b380c5018603ea035c003014201aa064cb1314a228c425c406b8006019453d8b170f16032458980cd00d6034c58e406b819a2c6c00180c91626162441d806514ee1b444638889010201ac58e40d3962e019453b8003163601ac21a88b51166067c58a40cd81922c4c0668b1b0006162441d80d303922c72069c0df010201ac58e40cd80ca000c0648b13019a099c22e8a6d14ee29f40698b1b03922c72069cb1b11b6174414b8b3f163a1e744d181fc819b2c6c00180c916262c5c2c4883b00ca29dc53e8a630da228c435688890d2a0cfc094824b00d62c72064c065019225d40358b1c81932c6c06481c916390326001812f1636032406988e68193000c0328a6314fa29b409780cd162e29dc53d8b1b052e03d406480e3111228cc2c086b1033207c40e980f1141503d6097883281c70a5c3c58b1b163a2c7c088887d0781034e30c810e819b21240ec8c5c819717441e740c996361f0c14b8889075902e61b18579052a04f4648850f03de2c4c3da858906561ab4571865281432c5c3bf8abb059e22ba04dc677162e17443dd81d9048a326413c406580ca2c7203fce9f042e0b1a035c0031636042407140698d8e21641bc406581362c6c001813300d211241b180bb16de04bc4ae80f7136e01ac4c2861719f2019414e807f13590196222852b0172032c2138065189210fc17982eb014203144d888430af20a7c07a85d100ce19dc15f40b98a561114097895d1542112408b814109ea11cc23880c907d6210c61c8c4908660bcc05180a1041226c42bc80d30532294458186a501720a2a03fc78708b101ae58d8003017604bc4ae8445028501a61b1882b0c2a0d1442881890f0a068c59b87e3089200043798b1300d22dbc07b88e700d603d45168a27154213dc4d58445070a059c2018427085a083c120807f155e03346258c390b9605d20a0cb270aee050203fc07f18862c9a0a1c363078a057408bc12f08920d8c08b8577102e2c9c0a0c42d051a141a099cb1509be026c1b180031636044c380813d086a203c5c489bd08e20e0c42181cb068a01a447381f6822f14141ad41138c321854434411180d628842708b8881372c5c0018b1b0136216436381090c2e33e408880ba8137000c58d8b15027a072422288630135044658b877f03ae04bc07a89bd157602763d9809c82132c5c3bf88590d8e075c22281c906c6057467088e7017603d609788230d9601aa071c445162a057440740bb85fe2c4a04ec86f15d60d7a04dc70109be04f44098b89137a11c40ae88430c2e33e42c287fb15421fba047c5cb08a5022e6a288870e4611da029c6911625013664f8c6b12be183a022c57305c2154a017c217184100ae10b874e804703b44fc40038006008c58f8b1c80530c4c3e540259ad2327c208400380062c72006c1431135000e01583850a1e000c54f89b7163622340158615004625fc58b8c8308ba13dc014812509be02ec5c48b950be62dac1268025052a006c0c68d2b18be1f74006857880532c6c015800312fe2c5c641845d1e1613dc71b8c9f053635a421782cd042a1cdc01d8e4f1afe0d8c54f861512be3ce42b18f1b00462c546978075010e35c41238d8703ea2dec10b8cb105b6318c720840b004a3a7c00d836b05de066c0148d1d048624b41b7833d0eda00b474a8c8f1d4e2e4c798889103c63c3c196802f17460c4c141815718be15e40978052805f264400b8c4d08d6317a016c85306ea06f2014cb1b146220bc101840d04d5009611c8b0880072c740118003009a0094239847118e9009610b8e8b1c6e327c14d8d69085e0b34011802b009a000c27b8b1b017e25ec39b8029048e07d41b48d7f1b0e00ec16d8c6301de1d3c7208b1510a234bc658844508ba26f41b1850f12be3ce478d8e4f1cae011474f801b06d6066c1c28ae1005a038c1598a15005e31340128a7314b630bc200812f0506294468e80f50c1234ac4298579030e0c4c029402f8566285435e802e805b00ac57085631e36013422e8f0b042e3a2c71b8c9f053635a421782cd00461854238800309ee2c6c0e480bf12f61cdc014824703ea0da46bf8d8700760b6c63180ef0e9e011474f886b067a1db41b1836b0036066c7278b1510a234bc658844502de257c79c808b01b2035c44189b1036621ec44986d7115a0bcc1f383eb0b26347447f8377005a028c099828f0ce603dc593805909b61c82045c02b16362c542b18f1b009a117478582171d1638dc64f829b1ad210bc1668023000613dc05f897b0e6e00a412381f506d235fc6c3803b05b6318c077874f008a3a7c435833d0eda0d8c1b5801b0336393c6978cb112be3ce400382831a3a00b2022c02b009a000c58d8b15088a26f455c83850c2a21445f18441041a269414b814102b224fc685805908d900a6011804d08e6)))) (q (q (ReplayFast.packedGroup 6 0x32c461b895f03ea00dc186895d05562c546978be3063a04ac72082dd035601b4745816f011e03bc79c816301563c2c78d83c91d2630bc7278e5680db2c5406180c5025e2ae44db8991120a2a7c446892f1936058c05589e508822e240ac8296806f36ac71b829b001e35a42178475059a02fc4bd8c3703ea0a0c0978cb104f2076417480c3018a18640018085157226dc7648b1b162e35f42f88d8701522f8c03686c71e361104727843d1e72058c4538b7b1e162d842058e411cae00dc17480c3018a04bc0b18f0b1e720a0c13c81d90c32158c71b84df17fe0abc5c48b3d00ca12fc0478e8b185e033201bc2db007a031c01b89b71322241454f888d125e326c52e8296806f3a2c01b40a9801e35a405f8d7d1b0e0214141812f1b5638dc14d842f08ea0b344bd8c3703ea257c13c81d905d2030c06286190006158c7648b151a62137c191849317123c2c16b8e4105ba06ac79c80ab1e36019474580ef0792112c7494065936e2c6c4c88905153e2234032817901ba326a047c01f002e0d1c1278515154e2d4c0768a40810b003c2b18ec9050636ac71b8c9f053635a42178475059a000c09782e904f202fc06280c312f632c461b895f03ea021401d830d162a34bc18e812b1c820b740d58f3902c602ac7858f1b077e2f1c5d482db1afe08a411387671086039c10c40859b5638dc14d800f1ad210bc23a82cd017e25ec61b81f5025e0ba406180c50006158c7648d7d1b0e3ce40b18f0b01563c6c047812f001e0ba40558f1b162e000c6d58d691d92158c4db828304f2327c14d82cd017e25ec61b8d7d1576361c06180c502c63c2c04286c701ee3ce471b842f08ea07d44af8cb10c322c6c0e484451d3e137c5ff82af02fa2e2459e8a1f065212fc1568a1514260fd45b085931c820b740d583bf05de2f1c1d58ba910d60af40778d1d1d16162457d88ab12a615cc054408f85b610a2042cf391c6e0a6c217847503ea257c58a8d31101e124c5688f1b085101b60978ad1037500de71b82d71c8201b401b80f911422ea41c683c880db112c7498c0d0765017e62283a4809b0be4429822310e6328201ac44517b1003e58e804d001e2c4c58d89851076162404782bb0c2e33e40658a1d0cfa01b45eb8adb006a33ec2c189c5116621f421085931156122451586bd0d4e1abc1934035809a2c6c0078b13006a261446d809900be034a036c04d001e2c4c58d8617143a20ec0658cf9000626142c4808f057601b467d8583138a246c2108b5514561582036cb1b009a003c4c28b13006a034c46d809900bf2c543248371010a01b4062805e81c723e419340e19d160ffa06fc56306a9003e01a812f0976003c29d884305d1034e06980df01762c6a06fcb1d006a01340698b1715761b1c58d861719f22164573862d025e26dc2ac88be81a72c7401a8b150f3902f64848aa5136e2a2205cc2590446069a04ec22704520f62033c00f08f1017e1ab8667162a04f415484df03921b9c06088db0202038407280991a2211ec23f84fc809b2c7401a8b1b0686031406186670f3a2c5441180ba806b26dc58e80351636027405d8617009a000c5508cf9134a017c58d809d017604bc0dd8ad105d1017e197823915720ea40b58b030b360f92026cb1d136e2c6c04e80bb017a00d430b812f12ba000c10b8e9f130a2a846d58e370536111400d8357196233e402d8069017235fc697807503f20b4c1168d87186e06b40fa8e4105ba06ac3a68e4f163633e40348d7f0ac60cbc78d895f1e72085c74f80bb15423c2c71b8c9f1cae01345188bcd1712347402f836f07720cf474583a70baa24246478baf07de2e441908e6310a6183c12c82230ec616a456281d4809b158c1978cf9042e02ec4c28aa11e16072c3f785930ec617440338a1d029a34742c0804d07723a2c484888d06722ebc17183ef1721016e09780f706ae1114178853309ae25345c8805b097e0aac14240bd800600d404d8b168163026c58b409d962a00d400189b7154233dc58b82a91636014c0d48279052a0a0c4c28b130d5a28c450e81f30235026e550823480d70abc61c405b86ae23a41f583e70aee253201acb1b00b600d41978ab9136e01ac58e83430c32034a035cb1d162a02744074035963a2c6c01a80bb013a04bc0dd405f985e0c0c02640359636026c04e8b150552014c5a6803504f1016e58e800300be26dc2b18b1b065e3c6c02d80bb025e026c79c895f196202745508f0b193e203c37b81c9068608c469786190b260c74473814d00d207dc2c482a11a3a01ac00d819a80bf2c6c02d80bb025e02740dd8b1c80b7027458a880f163900d60628b15101e0aa41e384d90bba12ac01a80df017a02c402d84cd099e017a06fc4d902a212ba04dc9b716362c7458b877f154207241a186190135014e09f812100a5033607783a2813b02741978b1a813b2c7458d809d137a03341a1861915a22ae40698b1b15422c540e480b881a711042c981c911ce0a5c2f487fb09de20dc41f89a9031d033658d809d12be32c479c89bd1d92000c5508f0b1b5638dc64f829b03920d0c30c8ad111ce3c6c2b180b9162a34bc03a810301760b244bd812f07261cdc61b81f500d235fc6c381ad1c820b740d583bf18d6033415080e90ba206bc46d8ba91a3a298400d819a819b07446178e4f1cad01a655d86c70222) (q (ReplayFast.packedGroup 6 0x3ce430b895f000a26dc78d829b1ad20b340ee8b73186e393c5bd8b1d130a2c4c5188589162a34c443484a10f3a192c0ff804d013209ec20780151036234c4478081075e1aa455180c8804f2c6c51888830bad001658e844509ae0bc402483310602016400b8617134a001409e868b015609c2002cb1500822c5c299822f0a66005c30b82f1088a2c6c4c28013162628c42c4894f04fe0d3414887cd049600140ec801504ee043200fc13103b22d945f18bec802f2c744af8cb100262c4c02a8b150cd634bc0218e37001e005c58b803b1b5635a468d81dd1ae235fc6c38b611c820a6c1668b73186e0b740f68e4f1cae048c063842f08ea07d40d58ec900060d0c06280c31e72009c78d89b7003e00c423c866702b205142514027963a0d0c0628445162e135c178802715a201241a8826505a216b202ac017162e255414388690c3204f45ff801316260aa458e84df00862c6c0e484450562123414483d50cfe01541ab83bd016e0f1414882e70362097c5828b27014e148428a83d28087003c00b8dab1c6e2c5c01d8d69193e004c68d81dd1ae235fc6c38b611c8207b45898e4f1cae048c58e829b059a2dcc61b82dd085e11d40fa81ab1d922c6c518858900060bbc1b781c9088a32c44af82bd1752019400b8b17163a111458d81c900262c4c09e886909be044c154848d01860a2433f801b016e0a4402a8079143e1244021818a80cb2c54697819d02320d0c1ab8619084600d478d8f3901bd00d658e801b088a135c29982f1159201241c0839102a500c60ee8d711b0e2d8414d82cd16e630dc71b8e4105ba10bc23a81f50356031c0158e4f19620fcc4af8e95005e04ec1b38031042e0f72018ce371636327c38887131d1608940e84017806a1b1c79c8b1d1c9e003c0098dab1a3632c423e829b1ad20b340ee8b73186e38dc72082dd002e257c0018ec916362c4c2c484450392023458d8b1d0392111442c8f39136e158c6d58d1b193e32c423e829b1ad20b340ee8b73186e38dc72082dd085e11d40fa81ab12be0b0455e8ec9162628c42c4879d006e3c2c78d844100621114745835719c20192018c0ef06ae0f246708e9317c6112c01881cf010a01c2046cd2f011a11143638859136e17c426b83fd19c6231421b89a913de28f41ab834308f2338456888430ce618d41858d20811b3c6c026835708f2146c670814501d6118422a813504262c32042c4a11af9013672b8e37193e0a6c6b4842f08ea0b340ee8b73186e07d40d58451018e007a01acf391c6e003c0098dab1a36327c658847d1c82393c72b8b1d053635a416681dd16e630dc16e842f08ea07d40d5895f002e3b245898003162a34c43ce8451018e007c01b8f1a803f3c2c2b1801f1e1626dc2b18e371636327c74583c9120a2a7c446892f1116052474a81d119ae10c200fce930791005e58e84451b56327c14d800f1ad20b340098d1b03ba2dcc61b8cb108fa38dc72082dd085e11d40fa81ab05de257c7648b1b162616240018e4f1cae07242b18017001e158c58d81c91c6e004c6d58cb11a36327c23e8e411c9e395c14d8d69059a07745b98c3705ba10bc23a81f50356257c1608ec9162628c42c480031e721e7478580371e360efc2148c2f08a2073c06d80191a6235f442c84a1022600c40384017962a34bc363866b10b21144602836f02760d9c79c80171e72111476484d707fa338c21b89ef009a131c22b8147095a00d424080c3088d005e78d83ab06aa3c2c08c818110a635f400f80170ad2107423c851b0c3203ac586404d8ac63a7c78583a1071e0c6c183860d1e620e6c7878b5b111a279a01bc13d0166009e26b80ab07fa00d2009cb1d050604bc01b82e9082a030c062861904f207640018b1b02c602ac4db80131226083408a89a515721ecc0138283025e09e40ec82e90c32045410687b3157226944db84151636137c3458b8900b22e1404682f3140a071c1a98297010a1e0a013cb15088227a414b82f310b605643448a3d147e2e2402c8261061611bc1da802712622b5415c40139c9e38dc64f800f050604bc658895f1ad202fc001803704f20ba40098b151b5634bc18e812b1c82013458b803b1afe0b6c5d48c6b05360b344bd8c3705ba0dbc74f80ab0ac6030c06281631e163c6c79c842f08ea07d40d582ef067a0e9c64782ab12ba214c0b7808e810b02541b6404d993e003c141812f1962257c6b480bf000600dc13c82e900262c546d58d2f063a04ac14d82cd12f630dc71b8e4105ba10bc23a81f503560bbc0558f1b018603140b18f0b1e72105c20a803d013a0bac42180e7043100f671b8e41162a3a7c2b18cb11ad235f40d282db007a34741ef836f009a0cf4209404d9a5e2c5471b8b1b1c9e0132009c12f015626dc78d80c3018a058c78580f71e7210546d58b1b032a0c3415282af09be2c5c6be8b3d097e0fd40098d3102fa15545c2807905e6210c4d8821b053e1d1c39f82e50515004e71b829b1ad20b344bd8c371c9e2dec6c3895f063a124c009844b07f601b62b1831d00260a6c6b482cd12f630dc71b8e4105ba10bc23a81f503560bbc19e83a71b0e3a7c58d8985089611946478e8b05f2242444681771a3a0e6440d4037963a003c2b18ec9050636ac71b8c9f053635a42178475059a000c58d8085025e0ba413c80bf0c32031406181d912f6) (ReplayFast.packedGroup 6 0x6a000c0b50001006e4db812c80031bc400040079636000c00280090022021c57080070f0a2a840c484031515001e00280111636002479c80071166000c48d89bf10fa158c0098b170046327c14d8d69059a35fc01d8061017e091c0138d1d1b0e101471b80d9163a10bc39b81f51c9e2dec20582ef1c822b8406b88ad089e26c417988831d3e2144043895f1962188c0b7821706ae02e45c883ed00363c6c0108d2f048600b45e38e95003e0dbc753807f1d160d9c02f8c69153e07941cf839d065a313466e8ba304160c4c044401f9d2a3a7c077886b003d00862278b1d162e0ac42ba8b85004205f40bd87ac80372c7429984d719c623fc02480a30fea0684339400796360014004801100262c5c0438ae1090a068c14180331636000c00280090022004c58b8023193e0a6c6b482cd1afe00ec03080bf048e001c68e8d87080a38dc217873703ea390416e81ab05de2b84043848505063a7c4af8cb1123a2c747278e57004a3c6c2b18a8b0f563ce45518e8b020a006c2a4821701de066c0de886b185e3a4c753807f06ce017c196870f10a60fc412180291a5d00ce3e8828b163a00061ab816f0002059c13e842705560e2c07b8b050039009658e844509ae0bc40248549034d008e0438ae1122626945a788b3090a049a00ac74d0775004e58d8005002200245898027000d004658e8b15000a012c58a80050012000c4db801115761e3c1d48ae1133a246c48e8013032a2adc4bf8217088a2a8c4b48e8b1d3e04f471b8c9f053634c40af82c9072635a45b987370ac635c426f8623163632c418e895f109e05fc141825d11be15b40fa8e4101de0da4015886b002a393c72b802302de111426f82f11a120cc40248cc7014617bc47f83eb0f220ef424a848b0a5a03b4027811f049223aa011cf1b1e72008c6178e9300fe0d9c3b6838f063e0c1c3068f310f3a3c2c5c94023989a074404a87c916a5005603d84971a65004e58d8b1302e616244178a3113b21802008cc9f05362c54698815f059235a45b98d71048e2c5c01d8d7f1b0e257c18e8cb10622318c71b8e4105ba000c58d800500122b844db83d7002a00a4225836f00223c6c72783930e6e07d40d582ef0562111474f812509be125c0ca85630c4605bc00d83570ad2008c68e8c071d2a323c75383670eda004c74589090b861d94182818d012207641538033014601643398f390cee017c01f83148027085c78d803b1ad21c3c1968c451e620d3c18f83070b82078c7878f111e16004c16a4023800a188c58d89850b1220bc51881f3012e276c1878b52803f323c387871106ce010a00ace37193e0a6c58a8d3102be0b241c98d6916e61cdc6b8824703ea001400481371d160da479c8b13105e2c6c4c2862303e61fcc68d8d7f1b0e2c5c01d8003136e158c5708cb112be0f5c33f82bd1d3e02dc631801b042e0d746268e4105de03bc304886b178e3a4c753807f06ce393c429870f065a00542228b1709be0bc402485ad0551006619a8b1a802f3ce4764886307d1005678d805e802305bc58a84d9024a33a400840138a3603cc11b823b069606f4056843880230d5c2228b1505e2041c5c881a706f61264011400f90d60fa2004cb1d0712001658e801700262c4c00f81a50006003c0098b13003e001400c8e4f1e72158c78d866b1b560a6c6b482cd1a3607745b98c37196211f471b8e4105ba10bc23a81f503560bbc74f80151a5e0094008836f191e0d9c1d380091e15005658d8017130a004c5898a310b1221a4250801511a6043200cc005088a0bc426b800f00262c4c00b801f0092338c2998617163626145188589003623fc01a8357184e15a40518425056603fc1198673002a345a008c003001e26dc64f80131a3632c4589866b12be36ac602803b002e2c6c2c18027130a28c42c48d691c6e06744298d7f00322aec22d83cb021a0ea462682951546004200fcb1d001e007c58a813d1a6200146d58c9f002632c423e8e371c82257c001804d162a137c09e8013002e21a44aa8287162a0aa46668b1b130a2c4c2078417002a294c40d831719e1013658b8d7d02b631ac0204043865a017a020ce371962346c23e8e41053635a416681dd16e630dc16e836f0ac63c6c217847503ea06ac177895f1d3e3ce44318f0b067a0e9c0c08c8e803f2c740028b15027a1364178844506622ffc055880f129a0594274848f015e0a1c0354005800636ac0078013002e001400f80319ad2327c68d81dd1ae235f46c38b170ac63c6c71b829b059a2dcc61b8e4f16f62c74217847503ea2c6c5898cb112be069423e82bd1e722c546988e410816112c085879d089a3c2c74a802b005e0cf41d3821703f6324a00fc005157226dc0098b13002e009c58d89a5006201742c1801f1afe1b8c2f8828b0996101a00fc0131626001455c8017136e00c402e84a11a5e38dc00780131b56346c64f8cb108fa390414d8d69059a07745b98c371c9e2dec72b895f162611440638017007619ac1f98e95005e2c6c2c48a310c2e269455c89b700ba110400f842f08ea07d4205802b052a3ce400a8217001e00ec2b18f1b1636004c5898a311a3635a46d580031c6e327c5298e8b0e22324c1b3805f074e0cb4785833b0a36098c16f401f852a2c4c139801f04ed00c671b800f002636ac68d8cb108fa390458d80170006))) (q (q (ReplayFast.packedGroup 6 0x1c78d8563068631440628e9f1e72058c10b800e800f0004008834280070014025800709be000400281e903ce07840f58aa1038a2c6c0da8053037e000c4db880f15760d7c0508a890b260dcc1a184450e661864421814d01060a8c2c4889f0761000e7458dab1c6e000400281db1b26327c14d81b51afa002c23a8cb112be0a4c1648193186e07d41b484df1636014c5c48007154207145898d1b01761624356883b056e34c45228e4101de00ac3ce880f137a1f0401b8003019200bc19f8e930ee20d02003c001162e06d2002cb1d000a001c4848001038a070c0da8901162d001600380090026000400281c5038606d458b88511636021c57086170aaa1de400a8357088a068c30b8b1b130a0bc426b8ce3171200344b7896b0a6a0f6c2d140158bfa0fdc55d86c7016a060c2f3891b12de25a4436814b0e06275c4ec82971486176a004c001000a001c00981c3036a2c5c42c8d7d193e0a6c6b4842f1c6e36ac23a861712be32c47458b1b130a0b340e2844506ae002403a82db02062dcc6c38c3705ae07d40778369002e04bc00c897512da1c0c46f88f108963a4c00a84e109ae26dc1e840159e72085c74f854317123c2c006809f002900667458c9f053635a42178e371b5611d4166800900ea2dcc61b81f506d2001474f8001036a35f416d8cb112be040c6c382d701de0e5469780070026070c79c8b1710b2085c0e2844b0032138426b8ca71e36158c0d289b715761b1c00f8d1d01160be200cc001000a001c00981c1036a2c5c0e18017025e3a7c1ca8dab193e0a6c6b482cd00ea2dcc61b8d7d05b632c44af81031b0e0b5c71b8e4105ba3ce40e280930a862e24785801906ae111430b8b1b130a0bc4559800d053222cc4b781de80333c6c01e40178026001c0d28b128013000400280070026070c0da81c11e7235f464f829b1ad210bc71b8dab08ea257c65882171d163a7c1668293101e1e746b88b731e16361c61b81f506d2393c0048b7b1e360b142b181a5002a347474982070895003658b885906620124344805911c2003415986bb077a0f8403b83e28027000458a84df000e004c00c8b13024a005c48481c5036a240458b401989be2c6c0e28a53036a04f458b816d09f6150c204401789fe128a009c019162a000400984ff01a1004e0028357088a38dc58a8019032a005c00380010036004c6be8f3902d20344785801d05e20024023848f07b1007610b8e9f1d16327c14d8d69085e0b3458a8d3102be2dcc39b8d71063a09740fa83690e9a393c5bd8ae112be32c478d856307ee246c48e817f1a3a15b47208e5702c20ee200dc001162e06d200ccb151626001c00b8027000204f457084df094626f427f801902fe0354067812c8033000458b81b4802f2c5400c81950002070400282171d3e38dc727829b1ad20b34698815f16e636ac61b8b7b1d1635c40da8d7d1b0e0b144358017162e070c0038f3902d2034478580091e3601b200ccdab1a6200040da8b171afa38dc6b48b150536057c6b88d87002e112c0e0813d0386001402080b31566203a003c001000e2c742228357083209b200bcd31162a257c2494013962a137c0dc8221043e1d9c09c821d036d001e00081bf000a2c7422281c1036a004c1ab84191086257c1348cb10ac63c6c7278d7d0386327c14d8d69085e38dc6d584751d920b3400c8005000206d458b81c500260d5c58e81bf088a106442182eb000e070c16580a307c22aec36388590db625844af8269196226dc2b18f1b1c9e35f464f829b1ad210bc71b8dab08ea3b24166825f05262e1426f8039014a35c45b98b8917ca361c61b8b6103ea2dec720840b05de395c79c801710c60dbc7858c2f03a20acc65c80e0803301d416d810316e6361c61b82d7089607d45bd840b1e720efc785853b0902111a009cb1d088a000400883570831004613480aa800f38dc6d5829b1ad20b3458a8d3102be2dcc61b8e4f16f6000458e842f08ea07d40da8d7d1ae2361c0e1800512be124c16b844b1c82102c1b782ef027a00dc0014005800207140028007024e070a006c045163500260598ab2800b00040038b1d04da0012003c007000206d40e28804800f2c7471b8dab193e0a6c6b482cd162a34c40af8b73186e00040e281c3036a001c58b8abd1226393c5bd84df027a3ce4217847503ea35f46b88d8719620c744af879d06223c2c4078b8905ae112c4de823d1c82102c0638a8915aa2b6c54f8a931d1600ac749802f067a002458a80010382203c0598ab280133c6c0188563032a0e9c4ba8009005600bc19e8b171e720e9c58d89851c6e162400c88d305ea2ea410b8c930e22214c731837d01c5002668e82f90e22085c6494007963a327c14d8d69085e38dc6d58475059a2c54698815f16e630dc0fa8001036a35f46b88d8712be0c74658831105ae390416e81ab0386110c7858f391d92071422580c7000e00dc58a40079e36158c458841a800b111420e40039e36158c00b40019636000c00280110012021c00380010f1e188c570882b0786062446784030b961df2000cb1d000600140048ae10c4600444288013000e1e3c1418b1b010e0d5c0d18985000215543bc80b50d8a2aec0c1899d12c201f4378814b04de1b8436d89d912de00744eb8253023a00340cc806280032b843c782830346021c00080d501ae) (ReplayFast.packedGroup 3 0x40e2888d12020cbc4db890f121a2e245f48bb1040a0ce2001c00303860002001c003000a000404d81b5162d001e00280011636001c0088009017604bc005805b050209d2005c0b1000900261ab8011197e10b426b83fd05e2111455081c5162a014c40789bd08d20ea45628ac907b20edc02381971566014402b83bd01fa0612003c4d7163600145508001038a001c05d8093137a0ea455e81b5162d001e0e28b15101e26f403783a914762dc446881cc8007000c000826d0685000e14d800300ea0b241c98b1b000a2c5405d8ec91d16000471b8dab036a07040978475032632c417b8c37148a07d407783690056)) (q (ReplayFast.packedGroup 2 0x40e28007162e2aec05e8445154a00242ea8b1b132226dc544837300ce04bc670882500d1001e003812f0ab5001e0008011000e0d0a004c001036a00040e18b17162a137c0908003000a00040e28aa5001212ec53c8abb151203044b9807308be210a004c003000a2a9458b8b1509be04842ea8b1b1322) (ReplayFast.packedGroup 1 0x44cb8b1c80032c7458d8003000a00043248b128003001c000826d0686001400180070002071455681c315c20d92003c001036a00040e18003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000400000000000a00000000400080008a014000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000400000000000a00000000400080008a014000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000400000000000a00000000400080008a014000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 74, 76, 85, 87, 91, 107, 122, 157, 159, 206, 229, 231, 234, 243] 0x804a00000400000000000a00000000400080008a014000820000040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
