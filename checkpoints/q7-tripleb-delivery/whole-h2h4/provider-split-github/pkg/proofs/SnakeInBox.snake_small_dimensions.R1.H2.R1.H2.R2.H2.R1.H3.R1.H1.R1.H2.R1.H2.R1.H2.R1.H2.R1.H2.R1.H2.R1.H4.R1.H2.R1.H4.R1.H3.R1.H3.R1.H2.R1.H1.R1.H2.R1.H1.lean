import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1686c929a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba16c2681d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622bc54831) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431823) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0xced96242))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be35c69897)) (.fork (leaf 0x19224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1508f0)) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de344678c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x15a2ac5288d) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e821) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18bf102ae)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b62744d88b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e638c59873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12e25449883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc558a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433865) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c456831) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1776e75cc)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe619c32863) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744c895) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e61dc39863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21e434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x16a2a4528a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762dc59893) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xde1a433847) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x10a16d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722a452889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x73066)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1696cb594)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742a84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3345686d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822c4568a9) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722644b889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee35c63897)) (.fork (leaf 0x11e23445883) (leaf 0x129822))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842e821) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x103133) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3446784f)) (.fork (leaf 0xea1cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de39c678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2b5)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239462865)) (.fork (leaf 0x1422744d895) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c234466891)) (.fork (leaf 0x104177) (leaf 0x124818))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1622a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x5b036)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x16f6d729e)) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16625c49883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d62bc5588b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e891) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1887092ac)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xda1a432845) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc33837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17aeee2a4)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619431843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2d44a815) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61ec39833) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a26c4681d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e434859) (leaf 0x12589a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22e454889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12c828))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x168eca592)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3446688d)) (.fork (leaf 0x1de1bc35867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x107147) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c631461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c53867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c457891) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1548f8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0x122814))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be35c63897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1736df2a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842f859) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2644a893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de37c688cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2b45588d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0x1d21e434867) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x10613d) (leaf 0x1e23a473869)) (.fork (leaf 0x16629451883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d459893) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18ff1862e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43282d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1101a7) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2744888d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x5702e)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14f86e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2d81f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762bc5588b) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c32849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1c22844e899) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea354698c5)) (.fork (leaf 0xf61cc3583b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b448831) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca19431845) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc39867) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1528f4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xce19431823) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44e895) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61ec39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433847) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822c4578ad) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722c454889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba1542681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622b454831) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c31823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2c45782f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61d439833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2944682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a432849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239c64869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3785f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62d459833) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2b9)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1a433863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ca31452865)) (.fork (leaf 0x17a2844e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43b875) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d22a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744680d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x6b056)) (.fork (leaf 0x17e2dc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 121, 25] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1706d929e)) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746689d)) (.fork (leaf 0x1a626c49883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437869) (leaf 0xc658523e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227448821) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235462855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2d459893) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15787e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b434865) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x14a19414825) (leaf 0x1c234467891)) (.fork (leaf 0xfe1dc39837) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1e638c698b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16e2bc53827) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x5)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1538f6)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43582b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3646b897)) (.fork (leaf 0x13224444809) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722d4598a5) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b635469893)) (.fork (leaf 0x1021e42c839) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742d84d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f636c6585b)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822c457891) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x154878)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1622bc5388f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2b452825) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15226444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x1722d452895) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x172ede2a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x10aa13) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2644a893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21a433829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14e29451883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1e634c59873)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43284d) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x87)) (.fork (leaf 0x1722dc53837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16ced229c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d84f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13625449883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1822844e899) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1722844c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66891)) (.fork (leaf 0x102175) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1de2c45782f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15626c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x152874)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x14622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d22a452889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14e86c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742a84d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1762b45588b) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a324628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15587a)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c31843) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d432855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1de2fc588af) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842c851) (leaf 0xda19416825))) (.fork (.fork (leaf 0x108133) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61d439853) (leaf 0x120890))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2b45288d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21c434865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a473869)) (.fork (leaf 0x16629c51883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1e62d459893) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b7)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x1422744d88d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x106a0b) (leaf 0x124898))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0xda1942682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x6a054)) (.fork (leaf 0x17e2dc59897) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x16fed829e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16626c49883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844e891) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x188f0a2ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xda1a432825) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023e470881)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x153876)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431823) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x202384688a1)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c63897)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e62ec59893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e434839) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc56831) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1696cb29a)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762b4558a3) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31823) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ce39471863)) (.fork (leaf 0x1422644b889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1171a5) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1922a444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x173ee02a0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1021842f851) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2b45582d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1181c5)) (.fork (leaf 0x1d21a433849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c629451883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43a83d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b3)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233464851)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15229c52889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x5a034)) (.fork (leaf 0x1722dc4b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14f8ee)) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13625c49883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744c821) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c456831) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1568fc)) (leaf 0x17a2d45683d)) (.fork (leaf 0xea1b434865) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39837) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a6ed2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac32863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a2744a815) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x14624c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc59893) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1a433827) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e43a839) (leaf 0x12581a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc56891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d22c454889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d62b45588b) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822c456891) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644a889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623c45883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1776e72a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd619c32863) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc31833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2b45282d) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21a432829) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c54869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc598a3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bb)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1622a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44680d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x72064)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x150870)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436831) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e821) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3544a855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1578fe)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc33837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2bc5382f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x85)) (.fork (leaf 0x1722dc53897) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619431843) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1622bc558a7) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be35c698c7)) (.fork (leaf 0x15224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18e31461883)) (.fork (leaf 0x1ce19c31827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762bc568ab) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f636c6985b)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11620c05803)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x99e5e38a5315d5099610981f3164604fc131cbf114a6060a100ca15040109865f68a2f13a5097e10c8286849b2854126425d8e062bb212dc989020907ce0f98be484b3214c5f34257814a02ec0844255945228541f4425384a21ad435d810502122374445891484a31ccc646873081bf22cc12440a7814e082408480df1225093e2328c4d08cd0936514838307cd092e06f810884932fb44e640f981f20422123cb2111ae2f140b08aec84032fb445c8200848b2504655893e84872fc41068182847f26443db865d0c4108ee2cd85a104732bfc11ac7031642235c5724233825e15fa118c64317d908be4c5865b0f761882100ca2904020f9a057cbed0c8602ba116c5eb15fe1cca115c109041222b44a340c9939603244e8422982221ea435a86ac844f1e243c78126844b044435a87090d59087e08882250db21ab210dc29118860a2a109c1ed17c908464a18ca7128d083e5be8b810771083652c8a5b020908264a9894d0211081e2ca8221036a0a1a101c8f1162e24fa100cbed070e272a0fac5e912a62462093c9db024d079e20083e703cb0e341c78102824f277c0844125824a049c08341e3870a0e04081417b865605ea0f0c38b0712040a0efd06520e905c60b88ee883bb05c477341db82e23b920ecc1711dc5044e0898e0483ab044c70141d1822638020e7c1131bfd072e0898dfc8287050c6fb41c5828637d20dfc1431be506f60a18df08377050c6f74147828e37520dcc1471ba5069e0a38dd08343051c6e7419d828e37320c9c00b1b8906460aa8d72831f05546b8418d82aa35ba0c5c1551ad906260a28d4c8297052c69e4187829634ea0a6c14d1a5d05660a68d2c8283347c0ac81411a2106160ac8d0c815f2f84057405197ba01420c1cbf102fb22e4544417b87f20f9a0bccbe50ee231d43b741778da21dba0bac7730d761ce20b9cbef11322a6c53a41719dbe0004770416d9bae1b0c6ec416b900620144038809021225a44b58bfc82d307a45f2416797c204fc0be4165856e0af45f286db0fed058652e8a5f0209057e5e18ae0829f35146a381498c6e2f9a0a3cdc90222372a0a1cdeb1bda04fe3708bf0827b375c6168dd88277381c704813783621c145f241139bf2046c6fd407b9b6a36cc6148d8c8017002c6d08db08017057c03d81551aea05446b3814f1aa6052c6a18113027604f409f8143026e002c839907119a5002e0058ce0826f04dc6774143828e33e209fc1431a0d04f609f8d16827704ec6934113829234d203dc15502a205140a5814d1b12362c6bb8d791ae6358c6b28d551a9e34f46978113028204f46878d111a1633fc03d8cfc8227347c0898d1882bf05540a881451b3a367c6c6815d1b0a35cc6b28d4d1a8a305c6a3415d9b1a35dc6108d7882b3056467d810b19f9056609e8cfe82ab35a408a8d6a82a305140a78d50828b05440aa8145028204f46908d231a36343c6888d0b19fe01e467e4155829a34c20a8c14b1a7d053e0a7814d029234ca0a7c14b1a81053669480031a55052e69b810f1a71052609d81451a4904ee09f813b1a2904fe0a1813f1a09050e0a3814319ed051e0a3814920e241bc66841498016337a0a3c13719d9051609d81411a2504ee09f813b1a0504fe0a1813f19e9050e0a1814520de41b46674145801633720a1c13719d5050609d813d1a0104ee09f813b19e504fe09f814120da41ac66641418016336a09fc13719d104f609d8cf1027a04fc8349067199104fe0058cd6827b04dc672413b827604f48359069199504f60058cd88277339c09bcbe119c5002e5ee8cd480130024636800a826b0024635800a825f0024634800a82570024633800a8253002462e800a800f0024624800a800b00146068006823700146058006822b00146048006800700146038006800300046028002822300046018002821f00046008002821700045ff800282132f8c5ef8bf8820f2f845ee8bf6820b2f7c5f18bf482072f745f08bf281fb2f4c00540f9919e001a07bc8cd000d03ce465800681e3232400340df918e001a066c8c5000d032e46180068193230400340c7910a000a062c8830005030e37c800681831bdc00340bf8dea001a05ec6f3000d02ee378800681731bbc00340b78dda001a059c6eb000d02c63748006815b1b9c00340a98cae001a053c655000d029632980068147194400340a18c9e001a04fc64d000d027632580068137192400340998c8e001a04bc6170005025630680068127182c003408f8c12001a046c607000d02263028006810f180400340858bfe001a041c5fb000d02062e9800280ff1744001407d8b9e000a03dc5cb000501e62e4800280ef001c2e3800480eb001c2e2800480e7001c2e1800480e3001c2df800480df001c2de800480db000c2dd800080d7000c2dc800080bf000c2db800080bb000c2da800080b3000c2d98000809f000c2d88000809b10a4004404b85b60002024c2d90001010e0c88004806f061c0024035830a0012019c151000100c60a58000805f0524000402d81720012015c089000100a60428000804f01cc002402580e20012011c035000100860198000803f00c4000401d805e000200dc02d00010066002802b000d005e0028027000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0xa8c7be4335866a0cec081432f9c7a1dec71f417797ca1dcc0bb432996320c8e5748cad15c10c1e1838d1c831b06346d4427f84fe40e218fc27f206d053e0a78d4885d70bac6ac431d97ce201c3e6431ba02a2c6c80b43199d26202c74a431797ce201435d87d0862b001408343139d8a0af476143119d3e3a4c74a8c44861f3cf44aa8f3e861b0f9460f83ee86172cac5f842e584120b9408441f183e22f92184cb7716e62ff2152cbef17020bbc230419b93ba27645fe41938a9211820c7c50b0336134a0c4c7090e1e04120aec299051105561118221020505465f286db0549051e38e871f0209051608585d682871c643898104827b235c57b891c82272f9c3e88c850f99012601980490205043636988050ff1002e09e83090226050c0a58de9028e063c0c4800b028a05440aa8dc51b8e05740868d791b6a19a46a3410d9a9a35940c98d771b6604346aa41939ae6357c6b88d871b3236846d64189831236040c9807b1b29063e0c9807b031e36646d7800b1b8d0c2609d8e12827b389c7128309027a3852184c14b1bca07140ea81b9827638420a5c1b9061206346d7814b031e366a184cdc3031a36846d4418d8296365c6ca815d029b05046be414b828206246c14141831a0c24185814b029a0c1c0a0430b829e352a184c2eb1ab50c1e68c80691a350c1676780071da10c0e78280051e0d0c0678888db1e250bfe7d4841f1f550bf68058b01201909fe13f9035058a40ca13fc27f17dd0be682a813520ad064682e800920bd063e0c48d8703220bac0a88d628313063c17c814f03110be61758d5e85ef2fb477c88bb1df50bd65f38b7b0d821f22178cbe503f6016c10942eb9aaa08c46ab41ed9b6636d434e8697021107a64718a150bc2245201acbe503d200d40f642e796f61e7c5b642e5912e2472171c807100a082216ac95705a90b7e5f386c117ce2dec42b87ce85b71f3c5f342d98d821f3a16bcfef09563fc216ac95d02110b4e57c8ae685a3235c57b8ae6859f23ac47883e6859b1f1c5f342cb95c6324457542c994a62d92163ca4b149a0412162cb8917cd0b0e074841b07d10b0645c89d4857f08540da859b05660a1a15dc8e911de0412034c5f900d22f9215cc0d501b2040a15ac451089e040a157c549086e14fa154ca7117dd01065f689d50082272a152c76717c9090e15b8197043500963c9878f17f900863c8879717f9007e46e8104803b2bfc00e859b0041007600e801b004a007c090823f0485007e57f801e854727c44f5810884fb30bc0f74267962e099a13ccaa1154e2ff200fc01d00360094010801f04ee2f942cd823e84eb096c5b24201939e2fb20bcca5714aa0412064c8df122902c67218e588043007400d8025004202c409040a791722ca412240a38146029c34240b184f202c4367801d004a006c010812310de1dcc13b870302f102c61008bed004a007400d80210216000c13c812310de28d4058863f02120824456841b11ae09f2052c0a501421a12058cbed019209d4058428389622fea13cc025003a006c010827717c909b65468ca7152103265f680c913a2272c08488b3015209b43fd4277856e048a132c0ad01761ff212cd01f02564082100c01d0036009401080f8822f310414440f98566048a020c09d01f100fe158825e807b2fb445c811680770afc0914021807600f400e80410486007c01f80030042042c57f825917ce0954317820104a70fa462c83e480772bfc01d885317cd092e7ab8f66847f1c0c59088d70509031e7da81291f6d00ee00e801b004200ec0208025007e00f400f811d1832042c001824304620af412a8279001a1a14128824b11aa08fc48b894d04ae1fdc36a8105018e1c0c5e18b2115d908be81f822e84970fa41f28c58848f0adc08e4243803a006c012801f17ca0adc08e423584ee4122117c277208d08a637e86d7045108063148252817f0bc405f40df8da62a2205fc8a117dd02e639a80b90e65028e05180de817702fc05d873081bf037c08440b181621ed43fa417f945228541f3411784b6272a06fc24b01e6244a013c51b02fd007e013803d003e007400d80410462045c01f810b04022fb41418bed146a090c2cd8bed146a000c57f82a304f20a94145885f17ce094435a86bb0c52092c06f81048403045c1008bed004e007c00d859b04ca2bfc5e3823484032fb408b8027003e006c1418231022e009c01e801f0076007400d804117da28d401f80030216090c1008bed0216003411786ff15fe091a100c28b10be2f9c154801d04622fb451a802104022fc2154c68515fe094435d86b5014e096c4e842a7877a31341df42a597da28d457f82790006212437f82510e6a02e41258249115a042431182468497028c12542a38d0209445f386b50d7618a4317810502120824469888b12310a863ba876e85232f94285821285072bfc46b82830e062c84142cae7198e2b92141c1f3042604fc591826285031dd43bc8bfc84ff40cc2a7903484fb252463a894684872fb45f281f30426143409f824317e2262c13dc8b9139509e648a8cab122509de821812f208909ae36d8a8881632fb412d826a815b02b4058873084eb1b5412d426795fe235c13342738db61fd212dc98b04b509c65dd8bd884df02a4084426d8f6e1ed4082426b8fea272c3db87b511660412134c65d0d0d) (ReplayFast.packedGroup 6 0x10ba211c5e9084610e223fc6bb0f1a1ce21bdc37b17c91136226873682a306e40c8408597ca054436d808488fb39a4738447b856e0a2a059c7fb01661fd2004cb1d001111e65f386bb109a0b6a14fc29f05322bfc0ba447786720ccc0814475842a085c08142ad855a0a2a239c943194a2512238c299032e0a2a11fcaff047d11be77580bf1dd902a631f834501521fea236c367013a0d0a235cb6b198e2da21bdc6db16320544042c08506f51196401846488d331cc48d4407900a101a05ec0bd05b5119e15b811888cb20245fe44639ee63e12230c6410209117e15b845d835e0a1a17dc2fb05b9116e06e840107ce0cb4193815481e72fb4456836701e6252212fc2b304bd11661048109115a252222bc3fd07cd115644c891881131ccc044873888a70624571418d831a11366408734889722e458b894888930f3408344478532090a222c8070211110e19c833302a910f61f58c5307cd10d637e8701020910be2178ca5086910e62f48432886b17d4590894488672bfc218c917193e2462217c5f51642250a09ec2090212226409e442d900e18fc3fd442b8bce245c205809318ee1a32214c0dd07fa0faa213c287186e0a32212c5e9122e108e04a8734884317740a2441f8d9e20143fe4419818602dc3fe44138d760e5c402408d922a023448e441189ba063a207c4f509a5102e049808d0d1102861a080a105b5102606b80db02050c2e185850b127d101e36987fc880b17840a2426d84da2fc2201c71716422b821ffc109041222bc4a443f597de0d241a588990d7e04221f1c34b01e20aa21f0c6bf07150f7e5218a4502090f7654d8a9d021109f65f2827d04250d8617482dc82df05bc1b043db83ee07ec08342c5858a153c5f741b3808a06cc01c433d867a0cfc08143d9949e294408243d78f3e2f9a1eaca4f11660de21e8cfd11fc507667e28fa103b10f3e7bf8f8e87973d747b843059eba3db2181cf411ea10c0678f8f2e837b3c7c7994187830e06f217ece971d510be67368e8284ff39b4744419d833a39620e5ce191c69035606a8e2e838b386471741bb83760c1474241bb83760c0c73741bb833a0c0472d419d8276072c722413b81aa06ec71840d5833a04ec70d408b821e035404882170115014e2118052828305040e24159828236940ac82fd1b7506760a0819d05f2369a12cc25904fd0e7e12c839e860f0c1c1cf43c99fd63ff21e3cfed1ff50f167f58ffa87873f2c7ee43c19f963f6a1dfcf9903b90eee7bb8f8a876b3ddc7c443b39eae3da21d8cf391e910ebe79d8f48875b3cec7a543ab83a23ca20b8ceb302e10ea67488ea2874f3a3c75143a59d223a92005c00b1ca107560058e4e838b36940ce4141838a05046bf41c59af6364a0c8d04b032106e682590508297052c71c4185829638da005c14b001638ea0a6c1851c39052e1d281b903aa07140a6814b1bcd0e960c28e228747061470f4191a09e064211ad041046909fe818827e873f40bc13f431fa05a0c7a189d02b063d09668048258860f401c12c42f7a00a0bda17fd00305ed0bae80082ea83bb3e9c0ee41db9f4a076a063cfa3018e0bfc7d740c7818e3eea0e8cef503a1073e77981ce837f3bc40df41bd9dde06f20b8cec102e1068675f81a083173af40c541879d76061a182ce6b0607395c180ce41039738b40ddc13b1c2d06766dc815882770bf409d81cb0376376c6db819c827704ec70542fd9b460be66bd8d8e829f342c0a741df9a12053a0c8c1df03220be482d41918322418a0efc1df05fa0be482c42fd8322418212cc259203a0bf4809425984b2409a17bc2f720360bf480842f784b24092175c2eb20320bf480742eb84b2408a0eec1dd05fe3eca0eec0c71f7d076e0ed82ff1f61076e0638fbc83b3076417f8fac83b3031c7dc41d183a2076417b8f0283b30c0c78741d186023c6a0e7c1cf03a20bdc78041d186063c320e7c3011e3106fe0df81cf05ee3bfa0e7c3031e1506fe1808f16837b06f40df82f71df906fe1818f08837b0c0478a417182e206f41898ecc837b0c1476d41a183ba06841898eca83430c1476b418b83b6062c1898ec883170c1476a418783b2061c1898ec6830f0c147694185830a07440a68de1037d061609d8e0e82b305640e781bd034237720acc13b1c19053e0c582eb029e061c0ac8185060d06ae51a8bec82a704440d5816f02a50a9620f89f707d509c65bd82a480130024138439d95e62c2c5734165856605921cdc68918f21a3a1ccc28918720a321cbcbe70fa231ec3e7424f849e2fba114ca5b04510e563e68be687171f2c5f3437f8fa22f9a003c00710f90df63b68be486f71dbc5f24379800222221bbca7317dd0dd65458bf086e72a4c5f84371951a2fc2097c12f175d0dbe5448bf086db2a445f84135826a16a21b5c1150cb10da64e68bec86cf27545f642dd80020b721b2c46117dd0d860888152825304a4216411b82361bea1afc10f011500e6085803883df07bc5f2435b88d22fba1acc45f17dd0d5e2328bee86ab118c5f7435388ce2fba095c12b0a4107ae0f58be486a30444356434f94ea2fba1a5ca7717dd0d2653c8bee868f04d45e8434593a22fb21a1c9cb17d90d063e48be6834f043c310418d8e062bfc39b414d834e06346de807b1b7e36846d28d91029a35dc0758d78831b36840c6433b9ef6))) (q (ReplayFast.packedGroup 6 0x17dc4a24589856603a421343ed87da31541f5438b8b360e2a1f4c41b01a60fa21b4cbed040232e41b444f9820a13e41bc4587857611ca1c8c39107c9161650a8a2907dd15f62be85839aee03ac6bc458183b63cd22bfc8df11ca04122becda100f515ee5748cb115cd101633084048af3062c74d8eaa8aeb15d45b245778db62a52237c15706c9062e237818a830f11bc0c341a188de06820b8c46f02e115d664b8b6e8ae7294c58b8aea8ae30ac414340e781ce018401c456f96fa25cc5b444af80ce119a23eca4d0a350c4674f8311063211f21c5c4af183a0e2a2b6c73b18e61ce22b5c6c317cd00fe0d8803e8ad32bc45878aec8acf1ea43d5810489331e7c24c456587522d922b1c2c50a922db22b0c41b00c600e407d811c88df3ae42478eb6829711bc0a5855f1c65052e0a58e4a8abf38f471f8e2b187e38a22adcfef09ca3fc22accb1717e115565f38b7b0681154e2c985518706115a2a7c59b01ba094a2a6c2ed06b107f6471842083f307f40fc8bfa8a972fb41a18cb306d1151e50188db07cd15160d580e907c9150e5758c8f15c1150606e8299022f045c145453f883611dc129425d9642097229dc8bb17d913665f886db16320dba209c8b917d90ea64c68bec851f027c28e42898512308c14743a587520e947498e951d16311473e43c397de2dec154409f8d12027c34343c188262f9a0eec1dd078506fe0ee83c08317062c0df446f829639321e1c4d90785074626c8fd8839f073c23781d11e55148e0e78f2683b7073c79240ef9f2e076a076c0ed01dd123e42d8be686ef01c41bb42c7858e148a22dcb1914a6123a0bec17d17e10f861f08be687ab310c22d433193120f520d9c33103650486036812089cb12d427240099466002229cc49d026e20dc14344a7894e38fa0e5c16d039514de47a88f3020914d657f80cc8a6706ac51780e907d514c6074843c8a5727545f645279f2a076a1bbc37717dd149603280388a4704140a186d50f36146a290c97316fa147e3cf846a81df03bc081451d819a04221bbc3dd0d7e0dda1d5c5df0755146e35c83508a330d541ad86c316021cca28ac1210209144e21f844102050b365f382cd068114460308276844b106c1f8412180be01643cd822481c303840728102823f047c607812085d70bac1e0450f823e304409144db9f02031e26d8f91018d143671e80211c7d091e033824681e71ddc07943d39ef60f4c7be41339b6a04cc6d9450582f22fc21e7cf3d18ae3cfa0ecc3cf03b113f65fd84fd03fa084a00fc8e3003d13be5f281af09dd140e45c82028a031fec64387f8834f0acc08f417d962e05f20d1c65d0c521e740d3419f833e068c08142cd992a0b3227fce7d06323a1c74d419d8bd6067218bcbe710a60c5a27dc6410f6e1fd227cc983130e04120d3c9870c82069a188cea1062239f474344f5851e307414344f381ca00e215cc103057200e216bc7010bbe0512137cfef1fe20b5c14140b381661fec137820089cb12cc5f88107155a1392278c4d91fad13be285816889db08c41a144e7945e0d0a1b8cbf106e632241b844e580060422260c8b706f1016e02d84c089c72dec5b844e197ca07bc60781f089bf238424744d595fe2bb224fcb2903050b0651782c0805b04740168118881f0ff41c3843c877f1354207420f96f6083c1778bee87571b0457c87328747078c22b431b817e128c1bc42eb893e0efa0ecc31b093e07620efc1df05d5031e24f80c682db05b41d1418788de061a0dfc46f037d073e23781ce837711bc1d5414d82da05320a5c16d0295053e0b6814f037503560a7816d01a901ee0b6814f00f50c1e0ef830684b3077c12c439f83be0e7a17bc1df05ed0bfe0ef82fe87870c6c1e143c186360f020edc49f03b5077624f8f9b03b9136e18d8fc689b30c6c7e444d78cb6197c0824347944e0d1a267c65b0cbe0582266c1a9035a040a262c1b5036e040a089c807022513060f58c3b03e512ee193832d020512e631f8200896f1b6c3fe4403978a100a0bdc59b02f512be0d782b1051d067642987328277053c0b6813b016206741978e2a895b23b4254ca2f140d129e3c88e3c894b1fdc64a87f48947234c46c8104893b1e845f3445395fe114a0eac8d715cd06160d58a2f04a5002e0b681d5030a38a4250849d001506160c2800a894310e470a431b9f8229847e1416d82da2f9a0efc31b17e1053e0a785ed03bd127e7cf8a291f3912760a6814a88e3034415b84708937037422b444781a2111a24cca5316e1125e44588ab06f1032e065836c831b1ddc381818c844b04140bc86d9044912565e18a4916e1124e63b868889232fc45298b17115e0dcc07b8948854f052431a82a687c3124463b83e080af007402b803887c32f9c40283e089232f9c40286bf05b5123e57f825c891b2b7c56c8b64891722e454a4251960a1b0412840cd922e033448a41818e061172065c0cb06dd014e02981808913150429f448785320694145448582d200c419e44558412115408444838412042444c891c88d311a448e408b8156022a22ec7730d7605d4639873a87170ac422e40f38ee6042204ec34301e60d9c04e810884173fe47ef8fe482b338f41058e3e826b153409a414197ce0e2c640839480f7050403d8158890338f43c68e3e887338f40ff8e3e81532fb4054442f92a6) (q (ReplayFast.packedGroup 6 0xc7618e8be685e32f9415b82f080fb01f445c8bf08c0f1ad40ce45a58b361692301c41b00ce00b22d2c3370b3d10a659085a4827b082446b851b02790cbe6388918863b18bc18e407d80fa1e7c5f3407d97e2294c0be83a9130a3ffc2cd8bf114a613645f281af027e01f41fe842901ba126c0d5843d09860cbc281407d97e226241d489851316180c303860914fe1b4c09f8fff0b36294c26c8be5035e182c07482b717ce214c03e84c302d201a4239824512a20824171894f146626bc4e0862f063a0dac349830880fb17842a2817f089624fc104807d013d182e2cd83370b3d18265f88a53162e0dca303cbf114a6066412d46039ffe239456785868037006c0b445dd94a6180a2a5c5dd15c907ae61a81ea88632fb431f854a80f311cc03c84308c0b2dec5b4460397862c5c475854287370e6c3478689029228a41dc42cb95ee0b2a300cf7d1ef6213442a85ff93ce27bc5fe44c1912613022fec0dd0b4d137e58c8a5309bd09760b08aff04b913b627681228bf73e0c06344e38f4e138a160c2c117d917e6034893e87871b041e1446f88de2fba05ec0a1017a04222eeccc315c505ae2ee896302d514962668524862339c47468310859b2f9c42982cc8be3236c47082528bdf0ff406945e5883603a4257434584620d12197c069056e05a2179c2f31fdd095e78e8256840b04fc0f841599c7a38fc1978be502b208122efc231023113a65e189850591057624e87a702b903b607684750ae104d627481348ba70c242e94059866e01622eec46512ca05aa23fc5eb0e6905d60ba847f0425176620081e501a5102620483e6804b27740124205840a041a154cbef15f22924154402593b2049c2f480248ba704bc5fe419b8f16066a012c0250e6916a62e98fee828f2bdc51f81468b3b076c2d444cf96be2d6419143b39e8a0eca065c18706322f9a04dcbf114a6032a042cbe517e21b6c04287f501361ff212bcf2d061e095a065cbf117ca1b6c13984b7010a026e04d80ca845f255c11743f787ee10541f54427857a03a421342e591ae0b92201c717178a100c42384cf0ba10d7e0f1835e8833219c38b859c81970db4065841902111676423859c861701a418541e784121762067c0cf03cd089605485d681df3e0407740d381a608922a0c1a50a8117662fa89448baf082422c85f508e506e636d80ca80ab2fc402a41918372064227fc6d106e9062e27f818a8b5f18cc31f836a8b5b0c8411245ab80f607122d4cf350ac33d1428c45579ed60c121f7c38306bf0fe41f7423581560d7a0decf1d0379020e2398083086106f60de830f0b5d073e20a8bfa81b7036c19c856082e305c40e741bb82e206ea0dcc23503710ece2d483b28a3316a47b1414b829616b2220ce490b550dde1aa8518843b2c5c10e40c381d6155a02cc6630185013e0278058863701cc1bb406b80d601b418d41578882055a0d9ca45036511f63cd847c880b238c202435786ae2fba210c5f10841169e1c183fd08790bce2d38ff085bb0bcc16e45d588e6112c03481ab0231011e196804683332fc436c817c808f066402345c38b863fba2e9caa51fe117464338799107d0c7e18f8bf08b9f3dac7b745cd8cba198408245cb87fa078c21e430d8b2e088422181e5061902c6058827e83bf0c8416141519fe60bfc0ef81508b932fc445b8a5509b10d1e5d88afb10b20d1a09ccdb5027236ca0afca5302bd0d561aa8bee86b7065c5f2435586b630ac1aa4157832a055a259c4b306b50d660e88fe683671e6c0d9435786ae31841ac44e5955e13922e3cf310b5d068675781a08b8b391c2d545af9e8616ba172ca2105c9170e2df8ff082371b4c54e86bf100a046a2e0c0b11ce50be605882f8800b00140f6418b9d56062a2dfc4b3096a041a2deca3f05a10b9610482e48a37179c48b41b38db2146a067c061019e06ca24cc17906d908765298bc50e1a13520abc21d02ad0e5e35d839686032df424c41fd8be207f212bc30104ad16ee44884c08b731e6c3ce81048b6f3a4c4058e9485670acc074828689ab235c26a43518daa0d422dac5eb15fe02e22d9c0e908bd12e65f689df09710b3636082cc84bf03a412f45b18eee179439a45578cc6097a23ec7130daa11f218fc8b909b10966510889d1229054612c831f02a10f7657b88d715d909b65f883dd06e609b445786d302110b9621885e705c912263cf846a8073155c244401d803a00e22d3caa515562ff22c3cbf10b4e04122a2ca2f0a89160e556810886270a54155c2ab05150ab614a82ac845f201c402846512b204220a8c235045e0542181c313045d04ee2c385830275095e12b83028767095c1d9424b84ae092a0a7c5830b0e053a06ac58301a901ee2c1807a8163161c058400b8b0e002c7318e7a846b40f411a422fa07a08ba2d7c2571ea516b62c38e5e8b57161c72e45a984ae3d520a3c14715d9169e0bc86d906dd169610484728b472fc451f805591720dca01cc05500710fbe1f38c2507dd167e20d80e907c911164028444808f011c073459d9796198c41f459194a62fc22c7ca53065116362f48108879f0f3c79642579e9a0e1c7a7416f8c5e05bc3458c710d1d030e075841b04a502f606180bc82df0d0412b839482af055c0b745879ca6127472a405980b217dc2c344f189e23f9a17ec84f000d061e17e81868b17) (ReplayFast.packedGroup 6 0xdd412e85828397072c2e284410abe0712271c0e9056e0a1a0f5c1eb17c9137e5f385790631135e517809c82b3061c0ac82f8806b2f9403382b7006911265f282b7089104be09789ed13d20422128c85304a108be117844488032fb44c38400871b0e34262825e898317ac50a891680f701ec2e284410abe16aa0b8c00b04fe0e940a7817085c7201c17144b39e8e14621d6c5230759124e2918f3683b7076c1d6414b829639d213fc14b1ced002e0a5800a827704ec13f4351827639ca0e5c57d039505b62be816c80f701ec0e5407380e60d420a3cbcb028d026e04d8be4852b16e414a444d8b2e1132207ca5b09250c064bd830085230a445f24325930a103a026c04d17dd097612e8bf081b30c9406c407180de01c224fc8db093d0dae31f836a83f3237c0fc405f80be181a255c8dd13061302254c8d50951033e1958593019d0d4607986bb0e7909ee13d8bec82e306840b842d196420b42022c045035a0cb4073414f9cfa0c641a840cb829e032a24fc55909860a12249c6d7093d120e2df805489032fb445c88d3030a0276043809c862b04740d584ec8273165c2fe4133826604e418a81ec88ff1cd42b58b0106c911562f48734810f021c49f436b8c66201c4ef836a813f17ac04f408392a6020a1ffc105021e0cf214ac1050d6a0a5204dcbf11632026a169ca3f05a50c2e582845485470a8c5f642118412084459485f507fd0c065e1830083e32f940f9830b03e10a46033829088a3124c346444d883603a41c183f088932f9403384ee85870cdc16144359786137a16ccbe710a60b620f5c1eb02d10df62cd847081932bdc44980c88183030405b837c884b28a421e426184620982204c8b709f1089e1138f7a88032fb445c84e6875f0ff420443ad875a0ebc1e78f3487db11dc2ec43e585f62fc451f84d887b314ec28284d8846f08dc1208118838b15f40e242e3900a0b8c1ec43df91ae175a186c41b06190f7610483d98a36120a157cbef11322a6c15743c39c6617121bdc4bb08021022157c2af17dd0dbe1d489850b490d4e2f58534851f238457f828e86a33a2c74f434f95fe11fa1a4cf2d061e171a147ca150bd616d4212828e82c7058c0f94027804e059a1a0cb190aed051e4708146863703dc1974087810e2522176c109088a18fc40042e18bd61cc216ec2e105b90b2e2bf82ca855f0d24642834e844f17fc7be419d960a1b040ce4043884a0422002c133090200140ac4037808600dc0e1419b844e066a0c9c0bf0ad6299c0c98bee82b72fbc2a485bf055e093c0ad8106855f2fbc17684b2837306e45f84295886a0d42128c5eb04a10a4e2c6815284bb2abc27f4205888a049c2d7810883f329542dd41e7857a0adc1bd41cf97e222e41ba40d981b201140f341c397ca07c460981f283831c3438181370ae22f920abcb1705762b9a035ca4900d5054e38180f30899000e19d8003089104ae15e88670515030e2168208803300645f2865b0cbe20f412e40a187b201ae5bd8b6c803300645f8404d960a0f0a01ccca11235006641c882701d6069400c859500d60ac410c829305360a54061865f0cb6070446d833f06560cdc050833d03ca02ac02680390cb6197c41d883d07be0f7201ccbef09ba10dc01c8153162e0abc2ae81f917f62fb445c85d512aa04ac0bc84ab06e5054e27b850917f5013620a83ed009a069a050c65b0cbe2f9c088845102a6055c26b856b17de224c1ef8b7b01420c6c1a082090ce219cc48d41c18cbe196c0bc883b107a07041ee8bee838300642ca80eb00d608640d280c305620a4c14a829b09ba10dc26984f70a120e0c1f28039039d01ae1b7801900d6088c110833d00d62fb4419883917ce10b420388b9162e070452a8a5709ad07060cc817d09b20dcc09f801901d620ec41e81c111d2135a0e0c1a50b2a137421b82210446063c58b82b715da29941048b1711720884225894503561514034802d03ca14a427981f309ca070c1a9418f866a063a035c65f0cb605e45f68833107203ac00c82b717ce10b4203865f0cb60dbc2ed83370412236c03586d90fea08c458b85d480d72fb441c80eb003216540d28be7117210dc26e8293107a04142b1825b09c601ac1b281c109b2130c102817c8bb710dc26e859502f2063c0cc82bb04120614225436f8cb6197c41d883d17de0f7c1ee401994a62fb441c883d003222e458b836f09ae1b621dbc2ed079a0eda0bbcbe5163205da0a2c5db0be6051202acbf1162e0152281ca53162e2b82190c3210a050f0e1e18bee8c272dbc64b8b648173123c14c80b88aaf177c3fc40c7818e155c7c14611893a13d2307cbc3130a28bc50a88ed0cc2281a2f7c5f7014d17b652482e68bb30e0c2f7432f865e24722a6c4bf09c1015e02b810280a317b402845258a9a2fba12ec8d704b9104e19085d8848b106c0d584130489079e007852480e301c40f34495930a1252303c06d0c0d037e06f8bf08983290c26044198f3210622ddc9710b75177e15e85de868f2ddc1a342a594520a92224c4491ef509d62c9832b07dd006602e806d04e9005e00c801702b10f7658b83dc8c1b0c245b8460b95fe1c0c14242cb94920b2a05ecb2109a9022604480bc8a83166c2a04553867a154a303c18915fe181a2a6c5bf0a9a041a224cf7d07a61122304c59b09350f865f38b7b07c1)))) (q (q (ReplayFast.packedGroup 6 0x36409385a101ba0f5c2b783fd056e0c7c58b8263027e02e471580b71fbe399c23d8297053a138c753807b15fe009406e8bed01b204841fe8015008a077c081802f025a0e1c4c5898902f606240ab412d91ae2fb445c8b1709120274138834d0309033e1e4819b060e3fbc7f88191096a0f4418140b987d2019c249407b9ed63d6c70a814d17da03646d0807b04fe0c440d081711ce2062c1d6824b1e3a0f3c1d285ab063239f41fe8f8d03723d7c7b783a702b2149c1ac81dd0792033c1c3807d07d60fdc05c841d04dd033e46b8aff17da22e458b83191cfa2ec45dd80d91f1a3dac244809d16f62dcc5168fcf0a1a3f4c17c820b1fca061c1bd825703220c1418182ff05ee3ffc7f983c715be16a406781d880c303745f6833d074606140308175013904964c589890afe114a07fc297055503d610a857081b72f0c4c28574802b003c00a8327074503664c28bc314a6184a069cbed0ac1033e300822704261e3c22a408991ae022205ccf5b029a052c0a781a1069239f403d85ab1ce2062c0dc8f5f1ede0e9c0ac852706b207740cd408995fe06c40d78285162e2fc2041c33b039501e62478299011100fe19a8410804b165c0938079056e034401f812701a200941cc822300f206a41f6403f8436034c27a402597da2fc40938079019e111c06c8aff035e23840d8854b177e2edc01f81f912de03442478083004a049406d88b1025a08141e080b90bc616e206cc12700f2034415b80f500f203640d4841281eb086c06984f481b70adc123850f03560d12067c2b701a2033c10d80f509e9034e1108067056e034420d80db03ca038c12380ff01a503d606d830c819f06b40d482b701a20c3420d81e5051a0fac07f824680f3165c5f8812701a20adc01f8bed117203d40d7845f04361274247817300f225bc51788e1081d01e601f812701a203d422f82b717e2081c0d782230436123c24e8173019e0cf458b8bed1172235c03c840903560e42067cbed1172033c4b78b1711d6135a07acbf117da22e401f812701a20adc58b80f517e206c458b88d715fe0a1207ac21b09ea123c24e88d702e603d409c81f900f225d40c484ce81eb03d45f64173900a0e5a09cc22107aa01140f240f592de135a01fc127056e034401f8207035e165410d845f0446154c29681390a16019c5f880f504d62fb207acbef086a00d45f6898507fa03d209cc03f17e2017409382b701a2165422f82070446154c5f684010c1e145201fcbf10bba00fa092c36706d206ac1e140f591720b0418a80f5076e0492048caff02a500fe09382b701a204e42cb838307fa0fac46b81ab17da00fc5f786c115f22fc445c8b17147e05cc04385bd026e14e423d844505bd00fe1c183fd024e165c5f680d107d606ac09c88d70a92024457f8bf111722c5c22589510ae60a145ac8b5b17622d045dd803f018607d20accf5b09b617ec7bd8f7d07a60c141e6815904ad07d65f6852b08da0d0c0a0814907720ef405f89eb0bfe07d423c8108812303442cb8551070602441ea81a909a50f4600183d0878708c4257433b89420f0a0cdc3c90675009601286bb033615b2207cb1701391036320803c881310c44a443d189b60bfc7e9820a878b0bac29383c509e20cee1838ff703220bfc18142138676084c27f43c787a23fd20e8c1d1078d0eee0e88fe8874f3dd47c343a59ee60eea005c00b074d0e7e00583a4860f40a4183437ba0520e7a181d02906050d462308bec84fb13f45f241f3838607ca0f7c4090209035e13e81ee80ef004406b407380ee01ca002c07b000909ae3cf840c817b1c0c05e41d584d62fc209dc1d5027509162078bf081b3003406c42018b42151a0eac1cb06a1049e10e8bf081170e14045411f962e0752041caff084501e646b8b1715fe020c45c84b903f20824093820100f2190428a403b8076047c034824484270cec3c4849483733c740dc409187060c9c048837a8187101c06141ef83de084c09f82bd094907ce0f985590bf10d0e3ec83428ac319041a144518bce11421a4cf1d1e5a0c3c2ce41b99e420d220cacb190371058e0ca816288a31a74228405788ee015a2afc7170ba1157620385df021914d65f88b170b45118602e8461007910063208400886310c410440b18162137a294ca1508490dce10e8bf0816f2fc445c8b1706e602dc0be411994520ee2071c41b08ee038c08c4523802a004c25d835e8a3702fc177832e8a3328744a78916823300a408c44f98cc613e2282c21d17e113e65e484ee89ef0cac27b44958a0a0cea206cb7b09290246206809109f114262bc85b6879f3c841e74375962e0dd2002c5c1000a0d42282c78b044d124e1b18168890b130c24243cf89260f3a27fc6bb0ad9058e0fb816289f30bbc2a483b889ef236c58b8ae08663234c19844ef930a12a2276c38307f216b2273c14f1cd20c42272caff0b61134e2cb84e281331a1404c850089031a5c3178684867f01745f8406d8c7e140202ec0e900ba22d452c859300da0cfc58b80df090101b6000859309a603a410e84e480bb0174036825b17d913960aa845e89532854254426d863a09b226bc4d717d9134e5f288b514b22ca4135447b81a211ea259cb290b150cc6449833081af035c1d143cf8ac212cc1e78f308883165421b84d28263170c098826e86eb0aec2a1425d97e2) (q (ReplayFast.packedGroup 6 0x2ce00f8b5b16822f9c059880510a61aec16d40b3831a007c56e81a917ce03145f6818d003e2d545ad8b591682166419f85b301d22f940a980b3026e06d40db81e5039e289c50e824d054a0cf42eb810f01fa31d45898295045611940a286730281073e02c8be4816716cc5f280e9050e0af41c180b28353007c5e1818d003e16640a6419588560422062c18d003e2d545ad8b410b320694144848f063a2fb4062859917860532062c4d317ca2c842eb8ca50189063600f8b55047e2f94269813702e62fc20bacbef009a224c0e841398a520a9459083de811b2bdc0464135832a2fc2046c08d122e29b4091c16b05b503ce5f783f50212226418d4089856e1334143407187f60a6c09a403d97e229045bd879f04d9007e1b980f317ce007c5f882390b2e03a409182290bd6214c5f6845b11b623642518545049a00f43148088809722e4104821109660ffc2a2401f81e6165c5f3879f17e2007c20382bd01d2109c143828d026e05d200fcbf101e6007c09c859717da03a4122804b11b623641a8818480972f9c00f859701e62fb43cf8bf102a6082459486db039e22e407485d700e204241c1804a82eb123c22e41538c7e201c28040b39642235c21680b3054a016209cc23901e504065f88a53016d03ce5f285970b662f9446b859709c606c42818bf081232f940b68e2b0106399c738406d89c62f9202cc5eb06a60242021c189051d007e0218be70b260e0c19b806d02a6106c2c2801f00860cdc1c18593083616140a98be7108e01643d38bed0e2e167c1b78bf1107e218c4358a5311c215a43068a2b140d007e12f85890b3e03a409b825110a617ac5f781a9086e15245f68bf106de08a400f809f0cc227f4080810503de22dc24b80bf08da03ca04fc8530bd606a400f825117de04dc04f8687029208d4262800105d20bec082813906ee07f416b87430e9e09720a9c0430b262f942d9817517d901b60218be700da076204cc62f100e026201cc5e70856102c01c406d866e0e0c2c9841b0b0a03a409685f1083216cc5f684190f3e068c03684270b92050c04d406d8bd62bfc1a9818d02a6111403641d98b262f942d9805917da075619b836f095204b20e8c1890339010e0218bec835b235c2b941a98c5209a2021c1a90b2e010c5f281ad17e2163c38d825e835b010c5f2859707062f9c3cf81d117ce010c0d48597084e06b43cf809a83a3214c2f5870315fe01cc1a784e501d2235c294860b06a61d143a582ec83830d4c0f641ad80861c0c5f240438b2e0e0c5f381ad008606a40cb84d28087214c2f58aff0b6a0adc20d80e911ae019c08e85290902010a0d6c1a90362134a0d4c70d17e2294c1918558818f0f2c063419b8b9e0e9a0c8cf6b0749010e1a9804282eb13e40a640c9819204120b9caff023d05c60d5841b0139049e20a8126815f17ac219401b8bca006c057415991c22bfc26040618b422f0c030415782960e7a03ccdb51b6607b434f807881e703cc09c415182f20ca20a6c337025904063308100827311fc2b6412d81d2106c129412787e60fc2092c5c30049048e1c7838c8203197410640ff8afe182a07ac0e909d903c638188510eea0d3a076c8b313ad037e2cb83ee816708945f640a980ea01bc5f6825b0c7e02a465280b2819f07440a840c597e22ca40ea40c397e2294c18f4097978a0b22044c0970d0d01ee45c8b290bea01c405388db030901e6350827880c33e341e2404b854a03c423440259ed60e947b783a70789006e15b86028023006c5f888d7162e00945298011009603645f6404b804a1e7c2b286090a85004600881270b4211c2022caff15c615d438481248037049c00d8bf114a62c5c46d801106fa150a01dc03b1ebd006e09380110b4211c2008c02500222fb4290401191ae006c5f8801114c2009458b85430992131c530879f0aca126c06c8bec8037006c5e185a1024e0ff406e843d070a004402584cd056e13d4019853e804713c4067401b97e22fb445c812700360ac458b8bc301ba16840088aff004606bc26484bf15be18241c5811701ea0e1c015848f00c1008e57f8bf117da22e4093801b01ba168458b801114c2047c09b870f0e12070407a825b004602da00dc02517e22f0c06e85a1056e2fb445c8b170022298457f807917de07540be813f00362fc458b802517da22e40088a61024e168406e812100f22fbc0ea8e2b01be3f7c15b83fd1d4e04dc38784f5051603fc12d8033053a399c04e807b0a6601140f1401b823e06bc26484bf08760e8c00d80e680f32c5c5e185a116f60cc424483a91316126c0c484c905a500460088bef004a01e45248b7b0f3e2db203cc0c317da00445f78b7b0d820aa406281270b4202241eb8af914920f8c1a5898b031201e2061c02500222fbc5bd851e80f301e423d40b98312135201dc18b03710056429834e8027166c2d08542802300445298bf0802300445f68025025a2fc2008cbc3024e16845f6801500260044044800d01da0ff406e838507d606ac2e58201075e0f5c5f8844b1172080c0618069057a138c23d80290202048a00acbed004a2fc405c8bf1024e037404485a1002a15c458b81170482040401d40b98aea262c4c48189017104b62ba89891316062405ccb1709a9008e1fe80dd17da02740d581850a66078c0118236802b02240128bed17e2) (ReplayFast.packedGroup 6 0x17ac004849d00ce106c07485f1122e00fc1238481041100fe05680bb0aae099201ccbe701b6068c52e8034803f00e45f38bed003e002410a821708ee04b201ccbe517ce002424e8067083603a401c855d17e100e67538be502da38ac041827f09ce068478e8f5b17ce00745f68e671ce2062c1e78197056e03a41458313083600e40388067073e06ec0ed824b007e3f3c7ff8009093a012c2948255145200ac1c3833908ee01247b5846b005e00c40b182c5038605a45f88fdf000607ec0e4851706ba0b241da846306ca01841c9826f026204a2025cda117ca00fc5f6804b056e3d6c7538f1d02da38ac041827f073e06ec27381a103b6092c5f383191cfa3f3c21c8197007200747ff8009093a106c07485e50c0617c47338029008639c417c818b030e3c841e781bd1ebe2fc4274853f0062070c7ef81fb0249012e5f38f8d178626140d180410cc212b2021cd8d0382035201fc009093a2f9c03a8b7b0a3e0ea401f8a290a6100fe004849d17ce2fb401f83e111b62dec28f898b131201ac5dd8039068e214c57b831d011a179c2f08109020a226435c8123065d00fe5f38009093a01d4096403997ce002424e8bef149200fc5f38bef16f6007401c8bed0a3e262c03d403f82ea214c31482f480732f9c5f78b7b15ee00245f28bed0086147c01c82b700ce038c088803104b607ac040849e80732f9c5f78b7b007e010c004851f075212741f088db14922bdc2988a2910a600e402580f2808704b401fcbe717de002424e8074803b00fc5f680090126088c6218be7029a068c01a8001098a00241118221188605345f38219034600d40008103066a172400e403597ce017c42985cd008500765f280650a16112401a84f301ca00740b3805300a100fe5f680930012088411183350432310c5f3849d034a028421b84dd007e0efc2208bf117ca156428386db0b9205340d188e10832050c042814d066a2bdc04a4085817a2af404284d906da14ec05580b2817b08642e48c4317e205340d18143142a12740a984370442088c19a80bd02f21784330840503fa03340348109083603a42ae40bd8b92050c5f886db09b20db429d80ab0442088c081810b020a17ac10f8193122902860498009188608841118335014204b2059c2bd0206038403184f3003a0ab4095815b0536074c016824f082e0a0a055c38906c102865f78bed17ce002404982230346028405582b517e2042c25582c68157024c004822104460cd45f68bef01422f9c0d18af7012b285423e8095021617ac064409583c2040c00083e5012a0b1a052c4f301ca075c12140a197da2f9c004809303462fbc0d2822104460cd45f280a1089e0ad45f8810b00ca12ac08281b3056e03842798291038e090c56881468143024c0048be717ca310c1108223066a06945f7850b15ee2854475818f006a0bc415b8067052207fc0e681c909e6078408182dd020e04545f8811b014228fc1578194814303ac3318242812b02fc0f440938b36024c19b812c81272fb45f381a30b362f0c020866103a901d65e1806a8013002410e8bf0808b166c0748252801300245f3401f81b22fc2004c00917da007c5e184ee803f007c5f6800903461984020c16101b500260048a5317e10026022823b00ea0114020801f068e235c5908bed085e02542c48075008a235c5f6842f16420d1c3cf8427083e054c00485d7021228b4652809317e1025607888530bd608fc3818aff017a060400a822d0a322eec3bc82810ad60c2404a82b301d2132c0da84bd09a206dc0f1824f0a8a05fc1ef80a5025e2aac5f8409596421e7c232851f02a614044e083de81271e7c25b8341100609e203ac14d047e0112027cb19045203fa022c01f17da013c2d0859b11ae0112027cbe515fe16cc27181b1023e2fc2020c01f00ea01045bd85a10b362db43d58094808301d45f6804f003e0104049409596f62db43d482ca81272bdc1a3825116f61e7c23e851f0bda109c0a983a91316096c5dd841f0afe17840748139019a245448b810914d225a44b5816b0126025428089b305fa174a03acbed003e2dec03a85a10b362db43d487ab0afe0cc4229407597ca01d4271408d95ee023428e409f8c521552027c04f003e2fbc5f68bc30662261425486610cba159c050404f97de013c2cd8af70b4206b45f8404f809e01045f7407b94920cc4062404f97de007c02785a10bd9013e5f78a4917da007c3cf807b17de0944213841f02a62dec5b489891316013c00f8bed0f3e2fbc5bd8b69075201ec0a98251084e107c09680e911b6109457b83dc809f08241638b21009d01ee5f78a49003e2fbc5f280750f3e2dec5b685a109c501d60d88197033901062c482b3026e067200fc041178a007a025c06f00ea05ba020c041003e2d6c5a08be70096007c05985990b11012e42985eb0d762bfc05d82da808317ac5f3885301fa02cc00f8b5516b216645f6804117ce007c05980fd021e050421b8599066e012c0d781b5036e2f940f2854917e208a40a680e9142a281404f404b8166007c2cc825e80830cfc12f81af036a06dc5f281e517e2091445c837101d201ec02081ab054a151446b833d009602ac24081a68283007c07e8be7021e2fbc56f819c821f02cc00f85990b1103f600f8b5515fe03f409b811f17e103f600f80b30b32097a062c14305a1))) (q (q (ReplayFast.packedGroup 6 0x5c4022400584122fb400d88d700120004621838315fe17ac48b8a290a66112c5f8400397da18fc037800315fe2f9c42985eb142a28bc0d18035014603b2001c0050412000c0008383003600240028bed0442088c621801f047e006c00480011886088c1108bed001600141c1801f1ffe0c3c7968ea71e3a05b4733815703760ec45f382190296053c0d0858107663d6c1a48191002a3f3c00b8f8d05d6082446b83191cfa2f9471580910872062c0dc8f5f0336149c07482b717e22c5c22584731b4206ac1528069005a010c2ad82f9030e095c0638fd30776082c0678fe51fbd007e10488d7067a15142258bf0802f00141048158800b002c00a8017001200045f3821917da235c24e8005091e0c745a28b4117e22c5c2a14017801200045f38bed11ae069426e8437043218fc40381150442088c621849d0a7a10b40a987f9067a0af45f2813f0a8a16445f880551172056c0fd81f0802b0054004800117ce2fb400b800a802b002c0008be70a922bdc46b8009093a17ac42986c1002a0b841c18209027a0c2c047851b065e0e6c5358673059900160748004802f086424e801f002e054c1ad401f95ee235c104832f14d214d200bc015085a123c15e80e90435002e5f78bed00122f9c24e88d715ee002c5c3825905ca0c7433e836a802b18bc089400b801200045f3849d0a5a14f4005400582a60012005cbef14922dec57b88d710a6013417a82d9017e052408c82e2800b090c5f240018002166c1338bf0800300045f6897317ce2df4004849d08d5000e46b80ae800300045f680c280032fb45f88fdf1eb6006c1878f2d1d4e3c746c6816d001638540e5827f073e06ec1d8824b0bd62f9c004849d17ca38ac0e28e67062206841a48191000a3ffc2ee834711ae2bfc5298101003e3e3428c81ad00aa00045f78fcf05d62eec6d08fef05e601e409d84b5094e137c00180cb0372095c7af83cb033603bc011400597ca06bc0058e151c56071415b8bed17e222e47ef85eb01d22f9c004849d068e235c57f8a53162e040428c8183027e001400b898900fa262c05c800103122eec17987910029005e1a382c908d612345dd8b7300420052002c4e103e6130c0c2400180363d6c7538d8d02da002c70a81cb04fe00245f6849d17ce007c7e780051cce0c440d083491ce2017c1878f2d1e3a0e7c0dd83b1049603a400b8aff17ce214c2f58009142a26145e184ef02b217344a98209000222cc051848108ea098428840179f1a00947af81b90162142400b81331b4204ea002cf5b00360c3c7968f1d1b1a05b470a81cb04fe0e7c0dd83b104962f9c2738027034236847c68349000a00ec012401f90a60cc4360809f03a1002e00f801b0012002c10b821517da127446b8b2117e2091413184e90da208fc45c80e9067a061402285ef04b605c200fc01b0012002c5f38c4101d22fb400f8009093a2f9c00d885317e2294c0be810104821f8c014862f06fe1c8c0b94029962e235c10485d4803f03a45f281971882214c10b8215067a06142c88bf1162e235c45c808700aa127411e802b0202116401e803080172fb40618be700362fb40138f8d003e3f3c5f78f5b061e3cb47538f1d1cfa05b418c800b03760ec41258be51c56020c733827f09ce39c40d0818b069206e40c88f5f033606fc293803717da04045f38be5056e03a442981970036235c00f8bed001212745f88a5311722c5c02a817d027e00ac0188209089625142ea818500d200a201bcfff17e2294c7ef80b700463dac7b7403197de13745f281150c5e0c74403848306fe0b142b58525049e07dc2a6402b97ca07ec02d4029805213442424027930a068c5e180410cc212a200fcbed17ce2dec28f83a90012127457b801b11ae03a442983e1063a04f410482a508962fc200dc01f17da2f9c00d80090a42310c221853d0b3d007e5f38bf10602006a00ec5eb10a62bfc38180728037006c00e826717e1006e2828009003e08641118221003600c4004801f0442088c013802a806300ac5f388530bd6002424e8a1511c2016404c402797da006c004801f17ce086424e81a317e2172458c86db028600e400f8bed0036009c004849d17ce08645f88153034600742e481430db62c645f7854911c2088c1c184430062055428982e906c20bec1aa83d9006e097201ccbf1021a08c40d1841b01d217942ae8069080a030424c40378cc21082018c0e908362fc450a8be70216018c0bc8151026a281408481e708a20472013cbe704d5006e5f38009003e08641108223005628545f28067093a106c0748853007e007c004844301d20e0c093841b17da2f9c10c8221044600ac0d18be500ce0adc0cb82ad0062152401c860308ce08c4025843f05d20b7400d835507b602d401b8027038500fe2f58aff02b2091c240803f0411012e5f8854917ca03a41218197088611341fd8067056e08641108223093a055402b810b014a039c0bc81d3038e035c0e185590a2e04fc13e836d0ff212c40ad880b06ae14bc1d0823280732fb400f800917ce0884111826b005500c65f78009003e0884111802b17da09ac5f3402b88ee04b200fc01d047e2fb4004801f042e085424e847717e213a4096401f803e2f940048bed0072012c51482b700ce04b42988339066600ac0f184cd00620d8c0b4404b803e2f9c5f28aff10a6) (ReplayFast.packedGroup 5 0x235c5734005800a2fc45f6801117ca2c841fe838311ae14cc5f688b9127e17dc114800c800b2fc45f688b900222f94590870301ba03641148a530db60d04004801308b62bfc10e8173001e2ec45dd8185145a134413c8005000d004e5f688db11de0aec0c2840c800b037415f808b067a0012007c8b9165217bc006c25b0139001606e859b022e115c2a7800d07520e040d58bed014e09ec034823101f20afc002400b802210d45f2400780222f9400580070525002e0088be5053e05dc068812a80132f9443282a0800f00445f288070c7e054c0b28610800b03ec15c4001800a166c002800117e22fb40038be701b20532000cbed000e2fc45f380d9000200141958a53162e22e402280e9035600242ba8add0035001e0008017000e2f9c5f68bf1162e068c5f88bed1172001402e860f0b0d001e0028275000100165f3837317e22c5c0028bf117da068c0908537000e29545e18542800f00145f681a317e2048429b818902bd00165f88bed003e294c09080050b42184c4c58374800b2fb400f800101d20fe4007801317ca00142998185070e0e1419684bb09120224024802f069a09c2002cbed17e200041fc81df11722c5c5298121000a0e1c06982bb003500165f6801f0016004c5f28bf100020fe40ef88b9162e294c090800517de214c3cf80e907ce0fac16783210896021c2a1806917762ec411780151312262c59f8189063a0e5416d8285073a0a9c35d87290546042416a824901ee08c424585d304ee1fb400340158f3e00041fc848902e20054107401397e2294c18f400b97e2294c0058b1711ae004a005c00117da007c01084eb05de2fc452980e907f2003c45c80230a6606141c383850912002c25d819f058a11bc26c803300d9008e5f88bed00020fe40ef88b9162e1e7c52980e900462fc45f68a53063d008e5f2804710a600941fc88db11d223bc167835f070e04440114025804a0e1c00d402597e22c5c45c893f010e000452983e70332040400d849104b6042403f831d167e13da011c0d3020900865f88a5301d200041fc8bef05ce002c2d0838703be0fac10081ab162e22e404388530079001e34f8006803f03a45f6800107f20e0c2cb80df002e0fac46d801f10a62fc458b81ab1172021c225879f17762d645d88b4102e208bc35d82da803f2fc458b8a530a85006e05b809c801b003403b40178b2e03d2007c00f0a4500560a48316800b001412d800b8f3e1812002c853000900261d4898502f5001638783aa80072f142af40018a0a00045f6810080030014004849d00022fb45f38853063a2bfc46b822104462d1c5a0800317e222e458b8573067a)) (q (ReplayFast.packedGroup 3 0x1e7c0088be507fa0a64013843d07020e140cf812b17e209cc32082c3009d001e0018005053203741fe8bed064a001c5f680d917e1001e21e8381070a067c08b815d012e2fc2001c01117ca001c46b8403000a001c0088be50032211c00140078f3e001414c80dd00222f94003871b0256045c389871911ae2fb4054842f04b6107c0848429115a1d5427d814302c2222c1bc400791ae00445f28b210c16001c008879f000a150404d40078022235c5f28b21000a037415e84870c1500160028011003a2f92002c00517e22bfc0088be516321c0c1fe800700222f9458c8bed0e0603642ec833714a615ea003ca530586) (ReplayFast.packedGroup 1 0x2f9c00080110006166c11f8be48007001400180dd0b4e002c5f8400597da001400380dd0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4808000000a000008020006000000000000040086000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4808000000a000008020006000000000000040086000000810000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4808000000a000008020006000000000000040086000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 85, 86, 91, 102, 157, 158, 173, 183, 205, 207, 235, 243, 246] 0x4808000000a000008020006000000000000040086000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
