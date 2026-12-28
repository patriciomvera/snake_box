import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x140e7a284)) (leaf 0x17a2b4558a5)) (.fork (leaf 0xe615429813) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b875) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x152874)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722644a889) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1596ab292)) (leaf 0x16e2cc53897)) (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19e3346584b)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14be9028a)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x102159) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2bf)) (leaf 0x19a31461845)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1656c3298)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431843) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16626c49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x145e84506)) (leaf 0x1622b454831)) (.fork (leaf 0x1aa15422815) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x185703604)) (leaf 0x202304588a1)) (.fork (leaf 0x1d21c434865) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14b866)) (leaf 0x1822e45b839)) (.fork (leaf 0x10aa13) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x11318f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744c821) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14785e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b616c2981b) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14f86e)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xda19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be35c6789f)) (.fork (leaf 0x114195) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 60 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x142e7e4fa)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429815) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e234466891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x154878)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2444788b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d636c678cb)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x14685c)) (leaf 0x16e2cc51833)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3646a855)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca592)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac31823) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa25449815) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 41 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x148e8a288)) (leaf 0x10e1b1)) (.fork (leaf 0xc21642a819) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18c7112ae)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61b435863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2744d895) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1626bd296)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c32863) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63746d85b)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61cc31833) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1488e0)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x6704e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3646b897)) (.fork (leaf 0x19623c45883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1736df2a0)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 43 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 62 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x141e7c4f6)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x153876)) (leaf 0x1141bd)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15aeae292)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14ce9228a)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe1742d81b) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10f1c5)) (.fork (leaf 0xe21b435865) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x14d86a)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xd619c31823) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 41 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 48 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1448d8)) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e46c8b9))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x188f0a2ac)) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1616bb296)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1021842e859) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10e1d9)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc39853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c4748b1)) (.fork (leaf 0x14e29451883) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15369f28e)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x87))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623445883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d232463889)) (.fork (leaf 0x10a16d) (leaf 0x11b806))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1706d929e)) (leaf 0x1822f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21dc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722c454889) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 46 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x144e82502)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x15587a)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23646b899)) (.fork (leaf 0x13e23c4580f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021c436869) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x14f69752c)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea35462855)) (.fork (leaf 0x13224444809) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e8ec)) (leaf 0x1762cc5583b)) (.fork (leaf 0xea1b432863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10d1a7) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(prev h 42 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 45 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x149e8c288)) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235469895)) (.fork (leaf 0x1021f43685d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2b7)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x17a2844e895) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1646c1298)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xe61ac32863) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1576a7290)) (leaf 0x1ea2d452835)) (.fork (leaf 0xba16c2a84d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4781f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x176ee62a2)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1422644b889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x12581a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1141f5)) (.fork (leaf 0x1d62b45588b) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(start h 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 51 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14167b4f4)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43b859) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x17a6ed2a4)) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xce18c23827) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x159eac556)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14c69128a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x10c159) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x165ec4298)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 57 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 48 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x146685508)) (leaf 0x1822c456831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1568fc)) (leaf 0x18e31461883)) (.fork (leaf 0xf21a432829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d88b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x160eba296)) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842f859) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1b23544c859)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61d439853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e891) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15269d28e)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x85))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232463889)) (.fork (leaf 0x10316d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1be2844f81f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x16f6d729e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13e2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 54 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x144681286)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xea1742c855) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1a233448851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1816fb2a8)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c32849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15deb4294)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c43786d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x14ee9628c)) (leaf 0x1e62dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3746a855)) (.fork (leaf 0x18624c41803) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4d897) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb594)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219431845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 42 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 45 3 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14968b288)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a849) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e636c698c3)) (.fork (leaf 0x104a07) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2b3)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744d81d) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14c868)) (leaf 0x1f22e45a899)) (.fork (leaf 0xce19431843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a23344684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xca58d240))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1566a5290)) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21742d84d) (leaf 0x79072))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae34c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x151872)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1a433847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45588b) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(start h 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(inc h 47 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14267d4f8)) (leaf 0x1da2f45682d)) (.fork (leaf 0xb215429815) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234466891)) (.fork (leaf 0x1021e434839) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17def42a6)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14a8e4)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10b139) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d63346584b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14d69328a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf61742d84b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1181c5)) (.fork (leaf 0xfa1b435865) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1686c9590)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc32855) (leaf 0x122894))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 41 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 52 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148689288)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b635c69853)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1578fe)) (leaf 0x19631c61883)) (.fork (leaf 0xf61bc3686b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x161ebc296)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61ec39833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16629451883) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1546a128e)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x5702e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be3646b8d3)) (.fork (leaf 0x13623c45883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4d81f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1508f0)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc39837) (leaf 0x124898))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 43 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 46 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x145683504)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba15422815) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x184f022aa)) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21a432849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15eeb6294)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c436831) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x114a27)) (.fork (leaf 0x1822844e899) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15069928c)) (leaf 0x16a2cc52895)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3544a855)) (.fork (leaf 0x19224444809) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1be2844f88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16c6d129c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432835) (leaf 0x123896))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 45 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1458da)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2bb)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x164ec2298)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xd619431823) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149862)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1776e72a2)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1a433847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c668c9)) (.fork (leaf 0x105177) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(start h 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14167b284)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b869) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1528f4)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee19c31847) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x159eac292)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14be9051e)) (leaf 0x1762d459833)) (.fork (leaf 0x108159) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x63e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17a2744681d) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1656c3584)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619431823) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21d439865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(finish h)⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x146685286)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15687c)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1606b9296)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x10c15f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc658523e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844e891) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1478de)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19231c62889)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14f8ee)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x117195) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d432835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 50 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x143856)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba1642a845) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e234466851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1548f8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15d6b3564)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2444788b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d633c6588b)) (.fork (leaf 0x10c16f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1468dc)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61742d81b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b23544a855)) (.fork (leaf 0x14624c41803) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x104147) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1696cb29a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xda1a432863) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de344678c7)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x148e8a512)) (leaf 0x1101b1)) (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e635c69853)) (.fork (leaf 0x102a03) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18ff1862e)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61b43584b) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1626bd578)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16629c51883) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x155ea4290)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc21742d855) (leaf 0x6a054))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be35c698c7)) (.fork (leaf 0x15626c45883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x173ee02a0)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 43 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 47 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14267d284)) (leaf 0x17a2b45282d)) (.fork (leaf 0x108153) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0x1021e434859) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1538f6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c53867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15b6af292)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x102139) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14ce92522)) (leaf 0x1762dc59893)) (.fork (leaf 0xf61742d853) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b235462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1131c5)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1686c929a)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xe619c31843) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1d439835) (leaf 0x122814))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1131a5) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 48 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x147e88288)) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b635c69893)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15787e)) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1616bb574)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1021842c851) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1101d9)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61ec39853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x153ea028e)) (leaf 0x1722d452835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x5602c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19623445883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x150870)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 43 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x145683286)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1642a815) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1558fa)) (leaf 0x118a2f)) (.fork (leaf 0xe21a433849) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15e6b5568)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1021c436851) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x14fe9828c)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xf616c2984b) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1aa3144a855)) (.fork (leaf 0x15224444809) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x16bed029c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xda19431845) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x123816))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 42 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(pinD h 60 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 45 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x149e8c516)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021f43683d) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2b9)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1101e9)) (.fork (leaf 0x17a2844e88d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1646c1580)) (leaf 0x1101b9)) (.fork (leaf 0xd619431843) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x157ea8290)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfa1742d855) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x176ee65ca)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c23827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x104177) (leaf 0x12589a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 51 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x141e7c284)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17aeee2a4)) (leaf 0x10f1bd)) (.fork (leaf 0x1ce19c31847) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15a6ad292)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14c691520)) (leaf 0x1e62d459893)) (.fork (leaf 0xf617c2e85b) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021fc3783f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x165ec4586)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c31843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d439865) (leaf 0xced96242))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 48 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x144858)) (leaf 0x1e22c456891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1887092ac)) (leaf 0x19631461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x160eba572)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842f851) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0xee1cc31853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227448821) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x152e9e28e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232463889)) (.fork (leaf 0x10716d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x16fed829e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 50 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x144e82286)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba1642a815) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x181efc2a8)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd219c32829) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15deb4566)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4788b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c437831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x14f69728c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe16c2981b) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea35462895)) (.fork (leaf 0x18628c41803) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14e86c)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219431825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21d432835) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 42 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 45 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14968b514)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43d85d) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2b5)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14c8e8)) (leaf 0x1722d44c839)) (.fork (leaf 0xce19431823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da374668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1662ac51883) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x156ea6290)) (leaf 0x16a2944a835)) (.fork (leaf 0xc21742d81d) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13a2444688b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1518f2)) (leaf 0x1822f45a89d)) (.fork (leaf 0xee1a433827) (leaf 0x20238440861))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d639c71863)) (.fork (leaf 0x13225c4a889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(start h 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x142e7e284)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466851)) (.fork (leaf 0x1021e42c839) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e6f52a6)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15ceb2294)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d84f) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d633c658c3)) (.fork (leaf 0x10616f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14d693524)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2581b) (leaf 0x110a1f))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3646a895)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x168eca29a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe61ac31843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xea1cc32835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 41 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 49 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 44 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x148689510)) (leaf 0x360300588ae1582a048030)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x18bf102ae)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744d895) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x161ebc576)) (leaf 0x1822e45a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61cc31853) (leaf 0x120810))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x148860)) (leaf 0x1722d44a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5b036))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x172ede2a0)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 43 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 62 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 55 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x145e84286)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa1742a815) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1857032aa)) (leaf 0x2023045e8b9)) (.fork (leaf 0xe21a432829) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x15eeb656a)) (leaf 0x1822e45b899)) (.fork (leaf 0x10115f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646a899)) (.fork (leaf 0x10d18f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c428831) (leaf 0x11f80e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x150e9a28c)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15226444809) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1942682d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4781f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16ced229c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10f195) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1942a835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14b68f28a)) (leaf 0x1762d459893)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2bd)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x164ec2582)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61ac32863) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121892))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1498e2)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742d84d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1776e75cc)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1a433827) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1a092c12503690c062748ce709d50bfe53f8d4514f10be663889f11a6e27ba17bc2a504510bd6605888485e30f4c63842ef909a31d2175c2fb05890ba61b9836d035d0b9e63881b5053e254c4fb42e189ca13b404385150365055653b815514f90b76606888485b7257453b42d994fe34d453e42d3839231b2164c9f31a6627da157cbeb17de1092152caf915f606c214fca0313fa06d214dc3fd14ee302463a4299950e2a2c0da4297943228740d8429593ea31c2149c3fb07ee06ba110c37704410a461ec83df03650a3e8999142842b08547b7428d842a3db2145c2151ed50a2610a8f6884f708547b341e983d23a0a13bc1e91d0109d60f48e7e84e707a473e427183d239ea0f8c1f11ce909960f88e7284c707c4738426183e239ba12fc1f11cd907e60fc8e5684bb07e472a425b83f2394a12cc1f91ca1095e0fc8e4e84ab002c7234253841637d2127c20b1be509361058df08493082c6f7424783e6374a0ffc1ff1b8509160ff8dc0840b08146da420d840a36ca0f7cda5041a07bc6cb4241841a364a11fcc65128d08b663286dc845731a434e407598ce01d2114cc09044b257c58d422188f2119a10fc7990f36320210ecf8112c23e0a10acf6300023d92109ca0d14223202108c1c518d9081e57e8aff036107f66e58dcd01571b6c0558c7283f3392c0df8e4c83e339a473587d483d73a14743817f18d907a673b81c31cf1079671c8e371966383a080c1011c45002e0058e331c46079c0058209041638cc0f28de51bea381c005820b03e638cc0f28e351c3638747078e031be608446f141e79bf232bc6fd41e59c46376c6518ddc8017084c0f4820b1bee08246f482071bb207fc6e481fd03ce07ac0f881f903ca002c8a0913f1ab1002e0058d6683cb07946ba41f983f235fa0f8c1f11b1907ae0f58d9c83cf079c6d641fd83fa36ea0f4c20b041207cc0ff82051c1638346fd8df51bca379c6ee8dd51b8636d410a81ef03d236546cb8d911b0a03c46c142159b4a1d9c6d04213841608240f98e1f1c42383c1078e071bea379c108cdd31b96327c6e6420f9c1e37e46548dfa841b08346c081b71b0508360f48d84841737ac0e08dec841307cc1038dd683e7082410581f303de07a46d38da91b4236546cb8d911b0a03bc6c1420b840a36da104c1ff1b89081e103820503fa36e2103c1ff1b8d08166d780031b6107fe6de81bd1b7d07f60f381f31b55079e0f581e71b3507ae0f881eb1b1507c60fc81f11af907e60fc81fd227e44f46ab41fd801635920fcc1e51ae507ce0f381ef1b31079e0f581e71b1107ae0f881eb1af507c60f881f3227a44ec6aa41f38016358a0f8c1e51ae107be0f381e91b0d079e0f581e71af107ae0f581ef227644e46a941ef801635820f5c1e51add07a60f38d7703d207ac89b91351a9d07ae0058d5c83d307946b541e783ce07a489c91371aa107a60058d5e83cf35b40f2cc671ad1002e6318d5a80130024682800a83c70024681800a83c30024680800a83bf002467f800a83bb002467b800a800f0024670800a800b00146488006838700146478006838300146468006800700146458006800300046448002837f00046438002837b00046428002836f00046418002836b31a46328c7c8367319c6318c7a836331946348c78835f318c6338c76833f002c62f8008833b002c62c8008833730a40054197984e002a0c8cc250015063e611800a831b2e9c005418b9746002a0c4caeb0015061e4ba8006830325cc003415f92e2001a0aec96f000d056e4b6800682b325ac003415792d2001a0aac967000d054e4b2800682a324dc001414f925e000a0a6c7ed000d050e3f38006827b1f84003412d8fbe001a095c7b10005049e3848006824b1c1c00341238e0a001a090c703000d047e3808006823b1be400341198dee001a08bc6c30005045635e800282271acc003410f8d5e001a086c6ab000d042e3548006820f1a9400341058d46001a081c673000503f6337800281f719a400140f18cce000a077c665000503b60038663000903ae003866100090376003865f00090366003865d0009035e003865b0009034e00386590009034600186570001033e00186530001033600186510001032e001864f00010326001864d0001031e3238008818b182400440c38b2e0022060c4a5001102fe1b38004817b0d9400240bb86c6001205cc35d000902de1ac8004816b0cac00040af86520002056c32700010276192800081370c8c00040998642000204ac31f0001024e18e800081230c6c000408f86220022046c15f0009022e0ae80048113056c002408782b20012042c1550009020e0a9800481030544002407f829e001203ec127000101ee092800080f3048c000406d82420002035c11f000101a608e800080bf034c002405d81a2001202dc0cf0009014e066800480a3032c002404981920012021c0c5000900fe0618004807b02540004039811e000201ac089000900ce042800480630204002402f80fe0012016c07b000900ae03c8004805300d4000402780660002012c02f0001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x98e2118fa684c30984131821d1f11098e21c8f9684c3108c7d2425984b2098410e8f8684c310e47ca425988463e8a10ac21504b211447a94259887e3d82124c28d049211447a84249887e3d7a122c28b048a11447a74245887e3d72120c289048211447a64241887e3d6a106c20d04ea037c7308262841b07ac74641fd83fa09cc13082591cbd07f60f58e8a839309240e481fd048a083412084408887178c2ef844287eb0b3c09c8236825306fc25b812f02510f66134813307ea0f621dbc517076d0cb60008335096a0cb218dc1bf02ee051c094400980120c6a261c1bd06810c1e48c830683bf15bc0ef851b07ca1682260c74b1a221d4225fc2bd19920b0206ac1c101a910962128c728973000449c44b383be2eb2257c00512ed12b64f78c7083c7078c31e44ab83821c2a254c0010659129e00186b685930b2463844a593f231c2250c9f318e1127e0df8128884f109c6394429885231ca216c42d18e510ae2158c72806f06dc01b41cb839631b21b5c00506d505860e18160838f071c63641ab835631aa0d2c1a518d506860d08c6a834f069c63541a9835231aa24dc1bf0f750f361e68c708933078c62943d587aa31c21e5c3cb18e1125e5ec8c7489232f7463a448980123152243cbd518e911865ef8c7484b72f6c63a424d97ae31d2102c1bd0d89079e004864a809f013c63540df84b6037c7208e370f2a38e206fc461049a388c0f3824d1c46118406f82051c2a37f412481c903fa091410684410482363c64a8d9083cf383c70981e70409037e6fc80df1bf5120e81383a92051068e0d18c6a88ff31d4605884d080111d625e81ae88e32dd469c8b6c888311046d1424d849a38aa192c325220d118e192910488c3093471641fd83fa373a0e4c1c91bbd025e07a81f7012d117e8708b9321c5117609b808d046d0f867ea83e11fad025e0de83fb012d116e786889b1e1d11668138a8d2051114e78688a11e1d11467a489191e8d113678d8f0d1e1e3372225cfd5140a3f5a035c465194e11ba034c06b00d20842206c29f081a06d20e6c1cd18d9111e5f48be51901111619e85df09c9110e5ed8a1b18e510de239848f08dd0f460b982cf05850c0637982dc84ab15f40b48546849f0b5415e4247892a125c107c6f30efd082e21b8a8d18e508261e88c7083f31fec3fe81b083e706dc33a41f18a260c02057c07d015e06ba0f4c7d1112a2222080cfd507e23f5a005c443088a07a40f881ff1cce07e41278247001607cc104820b1c8e38dc7248df9041e04046fd8e390e5e3732080cdd31bce04046fd8e390eaa3772080cdf51bc637cc7048e1b020238ba123c2471c0609540f28e16849f09540f2824f1c3638c40058e48888b07ac74844439d463a5212ec1eb1d1d07fe12e8443049a38c40ff824f1c39110e722824d1c56388c7218e39196a38da126c1ff1c32385c107820583de37fa0ffc1ef048e38120f7c24d088611140ff8205088207ba222c1fd1ba1110e0e48de0888311046cf869b1b4111066388c6d1b4201cc6cf443f9eaa001c7ab44399f1e00147c844239f3a108c7ce83851f3d108e63889811f3d10868308ae520c5107e86b8b8521b10c961928c748837448c0f1912484a744ac004912c849f091c7048253039208246f24247849e106c0fe8246883707246f1441189620b82143cf0d050e3c3a0e4cddb0dea37720e2cfcf1fc63f947ea8fd71f9233c47df40558d1a318c02a40978146025a040cc6d038a02040e4440f838206ca206c9431399102e44b8895053d102619b8424880f2dd469d8b6e880b42d429090b688071c3438781b082471b9c3c081231115100663a8bd51a822f721ffcc7518122bc45ea411d8f0604741fcc78f03690fd6650823687e731ac0b48c6b0266074c0d443d984d204cc11c43d7931e264c0d843d38aa212ec27243cf896a139c072c5150a2e06ca070c0e101ca06ba1e4cc7115ca0f521e1ca0b142a06d208ec783023a1dfa1e0c26b03650ee65518aa503690ede09a8300876b145c09a84ea876331b463883570afa0ca41e581c5016e02040d943af8e262af2192d10122060c945f68c728757228c44e8c8087532a7454b81b4874b261457e8b6e8743177c212439f997e072a1cec8a719010e6e5948b2f19010e661878bd4872f2bd457981b087270f3c63843919d823b5a137cf0d04de3c3a01dc03b18d50e1e3c8879306a10bd63e882f486ff1b9c445437b9502345c53d43738a4e31fa1b4cc6d039e33041694361940e0d821b3d0eb03be43b21b2ccd505790d8e85a90b7166a2cdc0da43618f262bba197c95f18120cba1afcbd91a5a2f7a1aec46919e611921adcff9201d0d6683781dd20e10d4e886835286af31c42be83ce86ab28a4519846483c3078488b435383c24452195c32b18e50d466018bfb19010d3e0ae818113850d1e15f8cd105750d0e5788c0b0fa22c6a191cc0906450d0638686c486672b445618466865f0c3c53b432b8852339c215432998da15f41694327a16a146485b4325a2021784881432392be29da190ca991901078688881e122250c7e42c885703610c761528bd4861f28c4187431b986e315218cc77f1a361e0218bc12703690c56429884f03610c4e6218af116ed0c465788228861f28bc0d841cf839e31b2186c88f1a56221a182c9ff14023202181c7491a36)) (q (ReplayFast.packedGroup 6 0xa7a2eccfb31f91174e63581650b9d174675d81db1d79173e63581b30ad2011c2c345af8b5e31c22e6c6ef0361172e54586e914f9172684a90a886172e141858c6a8b6f097413b44a39e0212867718eea891b04e4118446b85f60afa100cafd04010ee678688a91e1d0d0681383b920510c2e09c84ea825b222c0968884843f2e540044201927e12e2012cc75004a080460680e90b4e1204246847d18e607d40fb85bf023601ac57284950de616ac53e810d1492272a100c02518ea07b407485a708fa31cc60681f503ee046c0358ae50de617042db411b87060df40d74025804a31b2088c201040606ba060c1f503ee06ba014cc71094234c414a402598ea3034235800301d216fc16885e303ea07dc10f8c730b3611f40548467084a10a404980c1035e00a4012834701fe0bf417d82ed19660174088834109460c2c08d421f98e2280c5f38be318d6171c17d86950de62b842508781171a2e5410f45c785aa059415f45c59ffe401a2e1cf71067e3dca2cecf71128a3dca289c6eb14fa049c445446b98e231d4074846b03da31d460685bf15ca31c42e18513181a17042ce451398e617842e080a908520ea42e2446b88d607b457085c28a23144c28845c5950229f44a986eb0369170e606847d18e616742e0cc0d0de60c04096888a8b7f096c6a684968b7b22542c745bb8d2e0b222dcd01f2069059e0378166869b0d34254410d821a04143c0459d8b3a16de14c8a7c894b31c414f81b512a612922cecd190dd616722dac47d08cd16ce84c90ad218116c60be8c6c8b5f257c5c884a48417082c0d945ad89a210840f084d304ba0d4c13b45118a2231fa2d5c10b02261e022d4c2fd18fd169e2358ced08cd16967758f008b47271c69789c8824b1bcc53e8155024a1e122d0c8970dd6222a2cfc0010361167614c81b512a62a022cdc0e908fa11aa2ccc67b03e5165e0a6813d1119043e4e2810f13991656342878f0e9d16463c686e90f0909562a88254840b1bbc10242518f1a1b4c3a6424b8496094410840e381c6039c0d7458f8fa222322c6cb8d16f62dda2c3cc6b034a32e40d54151853e228c0a845858cfe07ca0b7c16f035d160617982c68aff12dc25a81ae8af706d414f8955094915e63738897111e347c445439f98da0e7c1694475897611d22b9c1390abe0cf42228cf909c5059e02080e702ce00da2b8c135035115be19b84a8828b051424f456d98d6157c09c856b834233140d1456983a6075c0d9456781521092246c48d159a31ca2b2c389071606ba0a8c305113a0a7a0a7c151029e2c6a2b1d0912155158684890a484eb420c82b82748ab740b48204557a00640722aad003202d154e7ed8ff0843b08747e2454b9f5e3f1221fcfaf1f95108e21f8422899f3c4c79344cd9e263cb2265c3611df913267738efc898f3b9c781427184e23b5a0f5c1eb1d65114674c8eb2887307ac756427b9d323ab212cc24108a23f72120c21d08723f1a10ec21d0482096413d8f78843b08747d84241898e09042678f3e898f13142668f28898b12742658f14893b0d842648efe86c30d842638ee886c309c42628ed884e3097c1388ec284bf07ac12f8eae83d7095c0f58e9a83bb2b1c0ee836086832b9424e41bd94621b2c0de88470dde0d022a0c91b0dc513765ce86a0883f313c59d441b989e2aaa1b3cc4f10650c26185830880ef18d403b40578c66015a0f7c1ef09b907f60f78e2703fa107c71f425783de095c20d8e28864b0d9c19244d586ce1352268c4d109a914d685990c68a5b42c48634527a1664312291d0b121891486845909e8a3b422c84e451ba09a0a2a28cd0252075143e811903a8a1b409481c450ba04640e2282cff92021140e7fd900e89ff3f447f344fd9fa63f9a27dcfd31fd113e61398fba842b3ccc10a44f79e6a085227acf0b1e3d13ce7848f1e89e33c2c79044ef9dbe3bca270cee11de9002e0058ece89bf002c76644dd9c4e095a0f7c4dd03de380226ecdfd1c29094e88d825284ef44641294265a236447a12ed119223d037e06f8eb6841b037c75a400b81be002c75c41ff841a3a7206fc4dd04ba09dc13280df03fe399226ec20d1d41135e1068e9e84a7447412941e1a21e0782192d0ff0649135687e832488c743ec23144d3a1f2118a1b3d0d506cd13468698366888343442204421a19e1102146d0cb05190a2e82f828a851341741444359a0b60d64210906886b30d6483b44519f8610e610e8fac84e73dfc13942639efa098a130cf7b04c1108e7bb8258843b09ec21184391eea08747c2443988723e4a211c4231f4108567a2821484933d0c12442459e82091221fcf3d048109ee267827b087e3cec2288f4a887f10fc7ac44cf9e4a133678884cb9df6132677284c79daa131675f82719d56097e0f58e9684af38f40fe41eb883e07ac138825f1cba38ec12b41eb83d63a2220fce25083737f470841c99b220722147cd8f0391094e1478253083644a2129c25322610a3e147841f0836449a20fc253225d0d9e1b390e9083e437a1b3c36721e5110622090e7083e4372220c36721e10a3614690e5083e436a146c36721dd0a2e145842120d90a2e1ac907a85130a24210906a85130d6483c427584ea1084833427586b241d2139c27304ea08747c6427588723e6a139c4231f51098e1318273043a3e2a139c4391f31) (ReplayFast.packedGroup 6 0xfce63582cf07e5191678682811e1d10ae639842b194210b227ac99713320c52278c4f509e23c347878f0519ba3bda2cec17d0c891486098831a8a3b388c32781e482273f545098fd68217044c085878685170a2c290426185161472122c24504c1037e06f8eca8a43197c29042738cbe426a131c2630b3a09cc7de46c984c63ee2363c2631f6d0a2682582888d6303d435845898b1231b2171c2e318d515ee2bd8c7087630ca41d846c598ea07ec33446758c560b44074817d0b0117f61be83f70bf9159e63985df0acd19662f186748ae315c4635417982f21962361c4b50bf917fe47685fe84032614100466f8a5619ba10fcadf043d08b6055822c847f0cfc11f4451898a1142360cc0908c1096e606825a8d7f08bc09c8c6a8d7b412414446bb87ae31c235cc17b006f01bc01b46b798ea286c5f586b59076184a359ca1b181a29f2358c0f7035d1abe249862108dd1ab631485bf95e231d2114caf1172208a226bc5bf18e90fbe26b851c87d70fac1f78c7e8d53097c13883910ba23a9a11ac6a908b231ca039c07318d900fe01f80430469198681883598cc241141ac405b80a6017c11a40498092016c11a46ab92222392354d027087a40a21f7cfd507de3f5a1f5cfd71faa0fac353c44b18e1156e7ea8cf11fad0fbe50283ef18e109d62ad82748d4b42a4351d08d212919f6636817d0cf91a8656d8ac115791a7e4be8b8516ed1a7663581ab192e06a2112cb9104491a6e0b68171035d0e161c2898118e11a4e05e81b28d1f08c402882368d173bdc22d8f011e2d190e07a85648b67197c2d941c5838a190a1e0c1d7035909a613483c08d1303a432946878c2a04b409246839e1a3c3c22988ab190110462ef833b082115262a68548889b3c742268ef71e0110162f283b903690dce85a90b7080a0dca0d2cc6b05aa069218bc12d11160c5c53d466f8a5206cc59a866e8d03197c84c467d8afa084233dcce3085119e61fc87868cef0cec0d9467598e6122c05484288ce72444442432998e231b4033857d072600d4194467190822fac5f0466f800606d225cc95d097119b663681cb19320732335c2df0461057e23e83fd0b4d043e4e6810f02be06d2334cc0b090d17ce31580e90be50fe63c683f8855f0cf415746678f0634543c3407380e61a6c638462f8e2a1d322f4c33909c5170e02d8049045d16d66358139008a0c760b881a2844f31d4605831c8447089c11184e48b5b0a4c2da445f958e2b3c640428f88be17a20ffc28f1d5231b46358e950ba207fc7588ec48a37117c2d644d78c5e146a13ac5c30c5e09d2146c45f05190d663178358898b0a3c26b44238b3a108a130c59d04c1072614781c9098a3cb2131c59d04c513e62ce84f88ccb0a3c0ff41eb83920a3c0f540df851e037a120c28f0b3a0724120421d83920a3c2ce821c89970a3c0e484ca893b0a3c0e4849c84b30724147859d04b23fc221cc1c9051e10e2331c1c9051e13147934271851e0724138425f851e072412f4257851e072412b41e5851e07240f24361851e07241b08f0289df002c27744e180161382268c45f09a10c9622f832489ab117c26a444188be1102210c45f084114862e185208a3b170c28e42898c5e0a22145c62f209e0a2a330c5c3210d197e2e1908889332b3c24c433f928a0cfc6394031834600c40d4465d82ee05ec0d7465b858632c41624183830606140d746598aee051c108456d98d6013416f856c8caf3c341428f0e86f318c462084be86eb0dd41bc81ae8cab31d44268c0d090d194e16884be865731cc23e832a8ca338e43ca8e368c9f37e438a8dfa8c9b18ac110464b82fa192617982c287bb07241478ea904e10f6e1ed83dd18fd191e56b8abc891b177c246464585e60b12321cfc118e23f8c7f2864187c23f2431fcfab1f6518f67ef8fe107c23eac2a5453588be42bc2f3853509aa1084316c1e109a60d4c316463b910e3494442463797222c6c4ad863683df244442581ee8c6f18dc31cc1f916d918de4bc897f036118d644b86e7111118a6318840089bf0d1c3188400841b25841e4400b851e137c1068ea70c6618a4005420d841a002a319c5d11d25170e83e8af720fd0a3e72c813b1cb507260e4868d051d16762ce85c318e518be8298ad120a118b689082528c5307fc06f462781b60bec2e3457582e615d42a3462598d601042a886238272068a031c0e90b6900ee031803b006d15c60e985708c3f302c5788be082af055c591461d8e461c9c0d8461b82be054c53c40f1808200da077c0f101de1dfa30ac785020e1dfa309cc75181a16fa308c78f0d0a1654687874a8c1f1e443c98c808c1b1e34373878480c300ec03080368c1715dc2a34609939627343468b850345130e37684c28c0f2da45b184868c0b05f4301c2fb068d06365c5818d164917f619b85fc82b3271c0ac89c48c031a3401b817118d517fe47f82bf02ca31aa2fec34b095117ee34a85f68bf3011401b45f78de60c620abc157163517ce16a8173057d022e04581b28be3302c2de45ef87ce06ca2a4c54918fd087e602821e8bdb30342f5c6f314ed009616880248bd342bc29a85ad0bcf43048618327214242a2012c0e9004a12fc636448d815212322f2cf0d114a3c3a2edcea904f50dfe2ed81e283fb0a7c205837e83df1bb444241e583de07940fe45e18382))) (q (q (ReplayFast.packedGroup 6 0x1f363be90b68f970e44776475783da1d5a3e4c1ed07e91f1e1c884c88f2f1e5c63a47c58cae1c2a39acc6b02ca0b3c2c4863118ea2bc460587350c5206ec4278853027206a45c2875d16ed1e6e7da8fc88b273f7c3d6900687cf3f541f38fd68b1718f43d644df8cb607ec26f408f818e162404744cf98d60b3c0b2869c86131edc0028404860f3bdc7078e230f7e194433184cf08b63b8a061ceed0f35023e061808f0b160c1c18485928b6b31ac16785b48f373bdc3458f010f351f0e80d86608f833cac12247bf9c1e388c32884ca8c5b1af42918681215a4304210862c89eb31d45788c3f181613d4200426d83da175c13683f48efb14a429581b28c0703cc301440d853e10320f9c685138d035606a81b10d2e07ca338c7bf0f9e1d1230fca030531172e5f5861e8a872afc4c38abc843b08741208553090b0f847d541e3890a078a29ecaf118823024338453b8a96154a25cc93f097114e61eb87a28a6f2fec230452f98161df224fc131093d0c465f184d685f331d450d85370a5e14ec29e85390b1231b4578860b0afa31c4604831112be2c9409e8c7115c2172c638895f15c2150c34a82f88f7b255c1bd44af966a12ba3ddc1fb109a0b3c15e47b9824e0a7a325c2e30c95118e07b80c086a70c9423183528c7b3f046388fb51f9218f2244cae30911130e36684c28f6f3c343b98f0e8f13345c3c447b5982a0892206c5a30d0a1032354c1390d511a8661f89910d411ece47e88f719011ec641d8c0b09ad1ebe3a7868d03450a5614a81b48e8f286c4ae8200820f041c3a347a5965a2ccc640477d8f4a06c2165c2cb05da0b0a3bdc6970b091dae16585b785da0afa024c95f00910d4e0f083530b6d012657086f3182a012238bd0a121521c5a269c4d306a51aa62f184e48a071dec3be8502851f1df4147464f8ed6193c35445358efa14d21eec76b0c9e0f7228dc77d0a35154e3bd85528393193c3b581c88a0b1dec282435b8ef60d6a0f5c64f03d50876327876b0439132e327876b09951276327876b093910e632784388cc7193c3b5866284e3193c3b5827083cb193c0f243918ed60e421b0c76b0c9e0d82277c76b09dd002e3b5800b1dbe3bd20f0c77d03c10d4e3be83528f5b1dec7fa47ab8ed63b723d4c76b1db51d863bd8ff68e932b2c3468748852b31c44aa857b1a1a0a52256c75b0ec212b23d3cc7115c21a5425247a5872e1f4c58d47a398e22b8434b84ac8f43257c59244e9892a03cc2324259825e127a062c4e5018a13a2120c76b0ef6193c12085530ab60962316c77d09aa18b23cfc26f1ded1e6e78c8ee309911e663b5864f08720e44319827084fb09f463f45998d221662266c4cd04891e56635804d0f291e5e578847e8f2b31ac097855f03451e0e09887188f0304e438c455b9f7e156c7e0477da212305c885477b9fd61dec7f58a1f1fd91dee63983fd1fd913863b58edd09c11136783844c8ef331d46208af109211dd63a68d090ea11dce142828103651dc60b58c6c8edf04bc0a2476b9da207ec769448181d2120423347678c6211820bac681215905be0ba816e87b30f6411c46bb899e108a11cc2690366029c11c40298d7600a23b2cac315a211ba12fc64f1c46194412f4757970a31ac1fa8139059e05943ab42578c9e095a3afc6c71f991d764c2898b03611d6605582308eaf00c413442578ca2095a3aacae50de60bfa3a9c46f196211b23a2c7fb09351d0e5908d35164511de247847708d10c76635804106391d061228f171e551cce39984868e7f07b432d473d826a145c271473998d60b3c09c83f5006206a4347808901ca17a40d946fb825e1392029c42500a610b20a4c1490251091637d824488471bec21142498df6092227bc6fb09ed085637d821484831bec120421d8df6087212cc6fb04b11cde2ef813909c633e427247358cb61b12399cd2708c11a8638986a08e632bc45c88b768e5f11d42a785468e5b2aec07c8466851f09cc147908d21291ca603982108e4f01bc3004723859e1602390c55118d516ce63a8beb1436125a281cfb31f9e071427d8ff70a06402c285901f07de40d429186bd0b66146a0e2cfcf03891c7e09c82cf0182028c118471d8e2223b4472471b826e145c27544a19e36113422d84a08e33177c1184717a17e42342b0466fa16a42dc59b866e8e173f547eb81010bdd1c2600281b48e0f09b41338c7e8e0b3f541e18fd68e0731c42c1807107951176347845d0365187e41d861e8e0316242978b748dff31d451984868dfb178c24846fb9e720b8c79b40df81be3aa4758466fa16a19bc85b45898b122e4463846f98e36161237bc33b09c5013e635804f05be06aa0eac919068e244206ac7210e4a06c202dc1d903aa31fa024ca771a7e29e201fc1b304d2029c024805b007e0352378c62b02fa0b1a377ce9508a231ac7628ec70ba23a9c13d46ed81d20b541b2c365057d1ba624a811b06b91b5e1b786d68dcb0b3c06082bc8b0307b42c046e392221c443c246e192320bcc44546df988207e4488871111c91b7651782da81c30b4407082bc86432a4419046db921e1e443c44543853206d44ab8a808a7f21340fd90c90a7e150c25d84bd0d620af41678c6a8d331a6434b83928db30b4407482bc8daf11e423746d18daa1e343a746cf95c217da32fc237194208e2302c0f30c09) (ReplayFast.packedGroup 6 0x17740f141e183c2094a376ca7d1a6229ea350c71505c61dd22bdcc71053e15ec34a82c8851340c4144468b85e61cfa341c6c91f9919d67e08c711f6a182c7e48fab07c21f6a13bcc090f41097612e82768ce71a2c3e046719f5614ea077c6f315c203bc06a466383ca09ea327cfcd0c933f8c28e463d82ca1922317c8350e3918b67d5860a8c3f3b8c77584c70fc908064ac82008c1b408481a460b887e1f6c3ca844b1f82152a0e4cee3093a1aec3cf81c884fb3c34787828704f917f600a800d0e3d148657a883d0ce113de4bf870f0ef512de25b81f50a41098e27b8262842b085413144f989ee13e2132c21509f107860f0826484bb078412e45058ec214122f2c761201914763b0900a81bf037c3d542499e62092228dcec70f51140e3fc8c7489eb288435044e18f6231d226ec6310e591046010801d082112d625881690aa2182a259c1ed0ce90e361c2838c89532e143804245896a17f20bcc17918d90806511820080eb01cc03a40098b1200241224397872e2002122cc7515e20912211c7d306cd091663a8c410e8e09141ff44058f4a42da1b3c6f30ce50d163e7874302861d12122c85903f211c2115c345095108763e987b483ff059439141c98cc6108a0c6c7cd2169031e1f790350c59030e809901a811f0724122400998d631b40b2800905aa023c1798c7518122bc4376408f98d6002416a8c6d02ca3c8c22c8e950cca037c3d584e10b123bdc60a8c750d6e2bc47718eef09e23c1410a80e90ada1cd426f8fab0c4e1dac3b887bb1232031c0dd84f90a3a30fc2e081ff0fae1bcc84687a90186023c09c84a11e623cac02781a9049209145c2855d0d8e063481e86d903ea07dc07490f52142432408d8477202616b4281418d98e225f44af8ae10c3e168a004cc6b18da059400482f30e7d00266358c6d02ca31d43a3873500121c5420181d50f760a2a004cc6b02ca31d437982cf15e23054004865b03f6125c10e8a4f0d66305463a8af118d60b3c0b280090cb607ec24b821d14ae04e45f186c5186e1cd430187f915962b540c686850f1e1f14487877719022dec50884a70456270a1a7c9cb1a72270a115c1db0d3908762c48c7515e231ac0b286b70e6a180c37982cf0012196c0fd8307182a137c3fc8acb0b2a063414c834f159616543798c6b059e305414c8a8312be255c63883f9036a326c3a786670956227c33f8905043a08aa1a7ca83100e18ba183cc150fa21d0c0a68888843b1374484418d9e463a5433280df09c21eac70782570dde1ea477884f1042a3bdc78284a11e5e09241318c6b02ca1cd4301864f01863cac12286c90ba23aa418384231f6a3f3c27d81c50ec2141484684f5207a43d4850845921922b8410e863d03ae1eb4207900d0a1a0fbc291851b218242b434086bd100a40d2004cf231c1e095c37787a91d2a199406f87ab1de23bdc78284a11e5e092463581650d6e31d439a86030c9e030c79582450d9213d481e82cf15e243d427084f1042a098c60a85d12142116486489191d5206ec18384231f6a07147e7876109f614143e2821d0e923c8c74a866501be13843d58e0f04ae1bbc3d48ef109e2085478284a11e5e092413186c91f6a3f3c27d81c50ec2141463581650d6e31d439a860309ea40f437986511c460b3c60a8af10ff23b8c87a8acb0ba2428422c8589219208743c280090c1a1e443c9873b211a0d8c4828139120e133c0d483671f562e1421f87ef0f5a403428683ef0a46146c86090ad0d021af481a9021201209042f284050d0620bc4ab834f031a12ca3a4c60d211a0d8c09c8587099e1d247d580ab087e1fbc3d6900d0a1a0fbc291851b218242b434086bd206a40848038ffd0f0229740fd84968f8b1d1c5788acb01ae03642ca811d0d9a1a44400828f862a0a2e3e98300843b3c8c74a866501be13843d58e0f04ae1bbc3d48ef109e2085478284a11e5e092413186c91f6a3f3c27d81c50ec2141463581650d6e1cd430184f5207a19447118ee321ea174422c90c915c231c47e0863d02721eb4267900d1f5614342a5821d2012408481a86bd05160a3c1ac90312026406a30fc61f1505154e3e988371111087610e85530c8a1f12376c6ed0cb607ec314473f859e1cfa27acc7515b230fc560871309ea2af229ccc7112be14e2403c95707f12016809901e900703f40d8478988fa0a4c2d3454395b2150a08ec3f90f120472281cffd0a0520063ae84b903611ffe1c884c68a070dcc28147f9985a2f9c23043af987e261c56c83ae86a742f4146c421051a0d4a0d3c1a91926069a3fbc1ff0f511e567f087ac82db31ac16a816d0f291fd622d8f168fe711e42364499985a2dfc47e84988fe30fe4201874e89db13b465c84e68edf058c3b7408f98d60b540b880410b0e023c15f47ef8c7a112c7ef47ed8af216f40da41e99a2a07a2207d0b5216e0d8c2958529081d167e2cf86b0857b1a6c15e464f9c1e3a546358e230ca2193a3f5c2732159023e0dd808e8faf3a546358c6d1d5217443eb424f81d2093a3f4cfc90fb51f9e09c855d0bba13923f2c0c304de3c5a0b0c28102c11f8e57e83150986081a349cf2f049100d601a86928fc33b143d447df860e108a3eec55f0e711f6e7ef87ac834b01340d2477198ea2bc423886c50ee21b623eccc7518160c5420047d784f60e42206cacb0819)) (q (ReplayFast.packedGroup 6 0x19d404080b7021e2c1c3e890c918da032c08c853882171ed458d8c710b122d045c58b8f070213a403186f3080619fc2cc858500e6049c07c890f0eb6042c3aa81870322048422f874b138a1d3c11f8d0f0275042e63883810c5631b40be876502a61d2c19982e3029a042c32d413b845a15044a6410b83da222207ccc71070218ac636817d1122053408580f909cd049e48c82f305b9046633f87d50c5605f406583810afa100c2cc858500e61ca42ed811902ba06040c389cb0eaa1d9208cc3f9036a145c08c87650e9d043e864862b15e231b40be80cb163e2c943ea87d10b122d045c58b8f172231c41c084e900c61bcc201867f0b32161403987290bb61b8408587650d3205643f8811903e5042e57287550a2e1e140cd81b50f22117c0ac40b7a19218ac636817d036e0ddc32680f509ee31c42be872e81032bc46368a29143631cc5188a33145e4324187852f043a16246388381010205f4315864d01ea03dc397408195e2351418787d3163e43245178a310a5e2d6c18a849b028628a410e8c7107022e3c5c58b410b1219d450d8c73146618ac27480630de602045788c6d219228bc5188675061e0874297858916b62d045c58b8f1a8a1f4c58f817d016e0bcc63883810de6286c6398315093604ec635810b143631cc5198a29219218ac0df8ae50ea60d5420a84130d6231ac1e990c8821731b42c8813f0ea229e205bca2918e20e04519862b0de6286c639830f145e0c543e9849b027606fc6a283011112243c0cb845f016e065c0a18c73087a0ea4093810f030e000c11f877d083e252205bc7550ea60d5420a84130d620f4c635408181f202043aa81910de618ac636817d02861f4c5728755030e0fe4371810b0e2a062409386e1068d02066a28af1145e28c433a830f0fa643242978b41163e28cc5148b8b171e0874638838116b60c5424d81430c5613a450d8c7300c61bcc07c815318da05f42c481bf06aa119435880810de629b40c3810a810314bc5c58b8f15e2087463887d3163e43241c08b5b062a126c0a1862b0de603e4636817d02762d045aa85890cea0bfc32586f3219218ac636817d18e20e0418a80730eee0d5c1e582dd016e0274179839f0496151c194808118d6065431e871d0471192e08e8919065231ac325814307f24324636817d027607cc0e0867b0d1a1a146358c6d03a60b3c0d5468583660cdc25d822a8cf731ac4e3874b072e0b8c33d464b87aa027412a44e782a60cca20dc0e902bd0ec619b84e682a7054c0ae89cc866731b41ab83b1038207ce0da83c303e506260c38143036a043c342823f138e25240c4841b154d042e1fc86e30f0e01cc09081b50d0a042c4e3412198da049c09088890eea092c32540f98eca0ccc572875501f2061c0c883f908be243c3c24751887a082a20fc41f167119d6864898b16b214ba129c39f039a019c33a402d839a00b410841a198d60b7c09c8253198a0682351c5db038f33140e3403580a600d42164535a1ea09cc3518534865b0d2c19641778bc612420a2c4c10ea21d2c0558ad1084904c60f68177026205121e4ca7d079229ea19cc1b306720b821b0c3610f810d6681983588e0f2b6416d43e387c61c1a0f7c7d503dd19ee0b487a4827f074c09f81cc8b2331b40b4857d0b210ba609c83d282a7054c0c08b1e806f06bc174865d006d16a663681650b511286639867b084d07462628c6d1d523ac40e8405f9dd63c1c250405180be014421347a982ca31aa232c71508c91e962a8857087af2e140d440d587ae03521b0c257098a3ac43f08eed06c21fd404747a1922217023cfc60f0dc5101620290b4834f069c635477b813e0fc208fc89f02a1046608f81190dc11afe47685df014e0b8c35f466998ea21343344747909a121a335cc75187e28a41ff43af958628a41d7462583ee194a30bc1fb0ca5094e1298c6a8bdf31ac16f86248b23075c033839e8aeb15741bf44cd8c32188463f439192fa2e142a88730811f095c2628eb10fc209ec1c8861f1dc61274047879f099915362a885748a2f2b9424a859088ff04dc28b84e685cb1d1c23f41e38a9a185c17281e287e304e4335439787e217ba14bc297072d149609b84e509ce14942a44779872602dc1e547718faa0c022edc9190bb51d8624783d48e930d6c2854615914e06d2092c615024919d609f81b28b53016c0e643e984d20fa438340e381c6119a1f3c2ed0b510f264b083c882031f6c33a83e702021edc35d4747988231d228cc2990f7a06d223fcc7515e211fa12dcc75109a096a0e2c17d0c56151a063cfb3038a3f3c28e84fb203e141428c80c6810f021c117474595ca125434345db8faa084213fc28304fe06ca0e8c5db0c661f820a0c14103a11d0e44388891a51176e22885db0a35083e488820e8e7f3c5c1244709914a1c243b94423982a108a327c6c70c9d1cee342878f0e9503be48880ee8e6b1bcc44546f181821bc2396cc75109a302c3bc45cf8036006400e85ce8e473f8c282471f9c1e388c3df865105f31aec22d81c8801331d450d8c6d0012160c0248c7080130be400444cb8392132c22d86ba8b8f03a42e3470198d61544377cc6b059e1bba0d2c1a518d51bbe09c81a88c471c2c0e087048b2f302c356440d92fa10321a9c5e706a5094e16f862282af2c8c0ab85970369038606080e083c7) (q (ReplayFast.packedGroup 6 0x30243588af10dfa1022028cc6b00a20b9463982b505620a741d68af1181201445c2878d0f1e31041728c73056a0ac4395884111da1bf4636810b02ae1ac419b813909c90eb63c085df02720fd4111c0a70bbe2e14045833b0445055e62082590ede1f5448883ad167e055a085cc0900a22e143c9879118820b9463982b505620a745bd810b1082091c4698b3f08361224223441f848a1ac220dcc410ffa1fec5a2830f17c102c663681d70161042e3c085df0272029c018810a80a3107c07b8c6b18820b9463982b9056a0ac4153829d08861ac4149833704562bc46048c6d04aa2dd42c4825318e6177c09c80a700a208ea129cc6d0ad2106c12984458faa0d9a221c25918121f541b3876f18d90d9e4268366883f31ac15a82b111a61ff446c87fb18da107c0de81b100021ac43b7877104b1107e63687fb11b21ff44698c6b05ca31cc15a82b1054e0a743c080ab08860f2c3ea82b10e56107c1804443853a0ac43c080a7015615a400283f905621cac3d0841f861e08143b7859e826304c460581ef093d0a96152833288370f2c2b483310455036607580d901da305428c4415914a163a1e0c04b0781104e63a8af1033504963e8812487e72b9437986e287ab3aa46368e0f0ca21e621e9cc6b059e05da1e8c0c10db108fe579823e852b1bac5458a8283fb31c42bc85bd03fa0a521e5cc6d039a326c0e743b78de6305438343ad909a1aaa0d2cc6b02ca06921cdc483000602ca1ccc5a1053d042e1db810a85930ddc0e241ad94060b2209ac1d3026a06b21bec33707a50db62f1849086c30c54606868686bf2e4413b435792321bcc3bf435595e22e445b6434395e22e4431c43339812066c6938486858b0b4406082c4821706cc072810a82971f540a58884865b1a341d689ca86532bf4103869702310bfe16f848c834f31ac09a81d3034d018603081ae85e331d418783fe8243177c09042e78e36339423f42bf888631d2087c0e9021d094e1298c6c84e3213436f40d583f20352126c27106c104060808c708497285c2a140b7819202da08cc0c90231047e0ce811e827f04fc6364247922218ba11fca19097108e650d853c846731d42488d45049908b61af8c7484170db419641678706059a0eec8a90e1106a65f48498816702cc813419b8d8231d2066c0cd01a231d46048398832f1d3417187ae811713ac04581a8832b0df41c1811106fa046c34d8148832304e416786c508b9062609c855f088905de2b58c6a82bb1d1c63a415b982a17aa0acc1c30905054e1e58211013a01ec358414d98e20bc464d83d482872a3c56a81dc8277177c19b82e8825b11d412a41279406129a091c12b1005047623d847300b5042e19d84ec81fb1df437b81b281f309ac08e40b3a05208d410540978c56018a045c031011500b61ed8392803b00b400e8c6b219218ac07b80f508ea31b404b838112be31c204bc255012d00b663582cf0059025e4af8c70805b4324635802d0c5605cc3dd402d98d6007453a8a73145235145198a2f005a31b486481730c561602016d0c902e618ac016891912220afa016d0c905ba04b44af802d12ae1f4c1fc80968163019c169402d805a31c204bc4030f0900b6315802c810312c431583810a9900b61c084e8803b31b407c830f037e28bc18a90c90c56020450d8c731a8a05f4091838507020e241c5853306ee159432180c1012e1bd4058801d0faa049c16382cf18d5007663980970dea43240be8577062a02cc001801d005a0bec0858073039615a463540b3a19202cc864841118e502ce0d983f28163025c37a8c71219218ac0e080b101662b8417f80fd123224441a340fd98e22b84864812d0d9e17ec14f87a7036a2d040ad80fd1a122732091c08118d6432431584b48243029c119411d814e08ba08cc98b03f21be2087c2d10de103e686480f9070a0e0463887a316b613da085cc7115c224641798123025a0b9a07ec61b02b6272207ccc6b0102432431584b518d903be06083d0816f31c45c88538810302045178a310cea31b45148a1b18e628cc864817d0c5602dc0fd853f109a19fc07790c90c5631b43878b4d16b603f41a18c6b02420f42077c4f718e20e042be85470e4102de51490c915e231b40be8081036e032c5178a310cea286c6398d45146602dc5a687fd16b62da407e810301f62c941a18c6b024214e4315838109d21bcc07786d715ca04ea077c6f30db60e04315811d122e03bc3b28ac7159e2b941cd867881df17cc0ac89c507f20cfc3a582e30cb605dc17480c0816f28a4864862b0102032c5178a310cea31b450d8c731a8a28cc05b80f90fa2042c17d82a701de1934638810f08360462085c0f90faa02dc0408a2f146219d408590c882771d543c3818707f1047608e82470eca0562090d0c90c56032c48c82fb0a720e0412387530dae2b440ac811c82171be427b80730cfa31c207cc0b7145243243158081145e28c433a8af118da286c6398d4514661ed458d8b1f18e22d045c58b8f070213a437987250dbe244437c867f024e166447a889100e6065c07c879f15ca1b5a05bca29219218ac5788c6d02fa02040658a2f146219d450d8c731a8a28cc05b810f021628bc5198a291a8a286c6398a310cea020405b810f219218ac0658b07024211f407485a70a7104865178a331452351450d8c731462) (ReplayFast.packedGroup 6 0x4ba0e9c6ed079105265108148807f074c63a401f803e00fa1abc49507e508b617d835682c708b463a412982c604a21a6c73318e90ac651282b080a330f4028423f930a08fa05bc0cb016d0d164bd8646835b13c40d6421585f60b120d6c1ad04290cfe61f898716dd0cce0f284c4865b3bdc22d8116826b157c09a42f9861e1952116cc4115e219a20fec5e30459051e0f481fc8253051c0944107893a0be2082c105020d0ca6072877d06bd0c6e63689190faa1a8a0f3c5f503cd0c462e88c6c85d707ec30942c181521c6215eca3318e90ae63ed87950ab6152a15ac33509c901160d78045006d0ac642984c2854f31cc05183a0853b10a42138ad1067e272a13dc435085e016a0a4cc3f0b9504460888149035d09666068315090d08465c58b7b16f1071e0e3821084a73f04638815309fe1214363425187ca0f8a115c1650c05083e6068734821f0bec08741ef82ca0baa0e9cbff062107463158604816331c424a80b0839b2bc436241ad80be1a4a0d1c2cf057905e656885a682c30cfc196403f8032008401f415991d223d4640415782b202ca099c1d302660582071c47d01c5054e27d84fd0ab63f320a8c25704f5053e3798ae10f15047e50089ff023e0e740a8413f9d621f8208cc1ed05a20b0208bcf051e3504563ce81b4821731c47df844b0fd1035634a81ac818f0ccc63a40b198e20d2c3814093812631b204ecc4118e9026663681470127160c108408f88b2171203dd027086640a203bcc7115c216ba03ac29106920822034c023003e31ac0998569099d019e2f1868e80b31f541e540578f262b543c24051981e24545c78488804f31d407a802715ee03dc23a8c4100ae28c451781f900a22e442384051853a1cac15382b1004e03dc07480f3075e015c50d8fff18e611d45178a3103f240f47078257098a037c0058e2303a23bc42788c4121ea15fc85090c915ee0ad4638847118da3aa41ea8589171e2e2c776844d00a2113c568844908f2054c7d5807300ce13e408c830f063e08cc03482490d8e016462088ed0a42094438e8611036a24340a1844680b3055c0538417031a409c8098c410ca242346358e9500ea031a028c0f3004e2bdc07b847518821cac15382b505720ebc02b8a2f146207e42388589143628cc02884d909b62e14029842d16de0e144c5875d08de0c7c0df842315ca1ac404e8c6b18e204fc05881b3017a0824039820e80a3009c07b847518822bdc14e82a705620ae41d78057145e28c40fc82b508e216246388a1b18e628cc1bf8059037e1ac408d8099086e1abc6368c730bbe014c2168c6b00a202c40d9843500b61bba02cc02701ee11d46208af7053a0a9c15882b9075e015c5178a3103f20ad4238858918da31c450d8c7314660c3c08c80730e5231ac02882d300f61ac408d8099013a10dc357820900b2016a03ac5d1011d01a630f824680b3175401a405795ee31043344055827200c2028cc6b0046007c6208af70ae215a426c84a9039a020c12383f4804f31d4028802718e203d408d82b5056207bc6364027804e310463a402798ea31ac09c82b518d60e445c882a70562014407a80f300d2094c0748027070a1cac14e81a300620e5402a805900ee01d4049839500aa015c1c7868d18d6005c1c682590faa06fc63681791816042c0a780d481271ac42b2822b01260d543988117022a2bc45bf8b7b09ca23243ba83870df9094e4af8ae102b501a61c0811b07760ef40df8af118d631b403482110216302c18d87d50c6d08ae07a83850d621594000834284471b4c3ba402b98da075c2c3802b06d1014663a8051109904c63fe84f680a3014463880f705ca31cc15a82b10e560a741158c6d03de04c414984f7053a1cac15882e518e603a4115805105720ad40f786b118e615bc4b08337000231042ef8c7115c225f419481f90362088c12980ab02ae109463586d315a218441a28b9118e10d1623884a5096a0d12129c00103f231c44be8c4111ca1dd45c884ac845706f410280ab02ad088e4be88ed18d6055c1fa813904462e445bc4205946208120f7c3ad18d504c615a82b103f231ac00083ad0d61042e12c876f181607ba028c2e518e60ac4395829d00a2042c09888c918d612343c080ab0ee904c61728c730216177c0288c41056a0ac4395829d01d2055c05580a70eea231c63583f50272088c1a6825315a210740cb874f0aa21a3433f83a50b0e04c4115856918d904c635881bf036204c4636425382160a7439582b1056a0b9402880e918e6055c0558775118e31ac1a680a705720a9c129810b053a1cac15882b505ca01440748c7302ae02ac3ba88c718d6230412c87d506021dbc636425398121ac419b822b0ade0ebc23783bf04a50d366208a3307fd055e3c08c6a825f153c2be8546821704bc63688ed1082014462082e518e60ae415a872b053a03dc074877501561b2c369810b181631b415882b502ae31aa085c29318121ac4578810b00020cdc115834d0dfa2b440fc8427028a1cec346867f18d6161c0d882550ad214845b7843d036a26744d084af09d9055e0ab8258825f31b4476884100a2310417282b505621cac63580e90eea02ac20d88ed0e56014407487750d960ad414e8b8518d61a340d1812f0d620004138441b8e962b4408583ad84b2302c0abc76f0889042e07b8c730526))))) (q (q (q (ReplayFast.packedGroup 6 0x2a41f483370099042e7ea8fd7098e03b40898a0f0ad61fb2050c03518d616140b380e90d6e31cc63a82d50c620de40fa8788809b31d4606883b09de0b540b282c5009a226c370404d82720afc060823a806b1adc63880a1006a31d45788c6b18e608542c28c7118ea302c1c8908d10761bfc63982d502ca40f404b90c90b9e069c80980b3021500d663a8af1006a2fac0a4847309c218c45198480806b31ac0268c7518162bc441d8c730916085424886ff0bc619641578419072204d41d980350349085663a8631187e018c519815a80cb075c17d806482db18ac25a40a198e231ac63a852b15e2302c1c8883b092242342398c730dfe0d3416a81650142173c0d390130b0a0074059903d02173ffc638844b1f7e3eac2778f2308b63bdc74a86650016099427f835b0a160fbc3fb838d065a1a4c1dd85b90d7a05b4339810b064905b63fb8ea91d2a03a463982d502ca17443e5866302720fa4711831d066e0852050c47d055e02840b683748a8331d4606830f069914ae63a883b09de31ac31885c712320a2c638815b016e0c3a239cbeb1076302c23941e7892618840f3451d8a1a1f6c1f78523200e0e7c306851c864b401c80d8661212a13cc2f3842106a20c92144d01b02ea16e4144450f8a5a143c1cf90b5216e0974295854106a10b3616685b68b0b31d45148c3f15e2031a2c0c61d049515de35a8c748a3b078435e851c89fb0e7c27e414786a2078202cc1c10c6a15a402c40d581aa051c2bd455b8ab6095a2b7d0c908410ede51383b6824b3054092863a8ad7243c48b8c80885f10bc21a8c7e8acf136c2aa43398abe0ce22a0c39b0a8105062b481410365149e57b865484c3143430682610a4d14861cf852089fb13f40f045618a1a183428b415b92be056a192c32503c1156e319813e8a9b406c263859283d7079431981ea8a972b842e6832e8a1f14b42874505a12a09cc26a85e7073e141228ec1750a3914c680385308a8f0d4412e4325864a150e29684f1064e42822a0c661084242542f3453da12a135229cc155036914ce4ac85ec8a63134480d83ef098a149e29186bd073e05d4290c1e10a3b430427e451b8b72145e1f786bd0a4605d4287c39f2182141612e84fd88420d4227dc561217d09ce139852689e709cc85744f18d02149a26ac681215d134e810903689a3407c28744c5a03e40da005c00b09e512a600584f0873f43d42684387a1ea13521a8d0f509a50be61a88c7483970e7c0e542699a4612a2128c2f918e904d60b2813481ab0354638419f84a209a20cec19f033a283c44f83ab07850dc61b88386893f127c262437184ae0dc20a1c143036913be63a884118820ffc5188af1019a07e438e891089d312c42bb82c8829f2444388814e83d707ac3f043b38abe0eca25cc4c70fb5042e7d5810a8733305425c839885a709ec33641cb83960b4c3ea89190c75139e489821e887b0dbc3f9414f8d2a1e3c0a743bf9dee116c1df42c98a9e0b221ddcfab18e23efc225864e82173ecc0854369874a10f41dd406580ca0da2262cfbf18e21a0c26240618236018209ac2d5009a04d226dc4c70a75136678788a51e19132601180210891131e06980d70e0903b607580ed0e09006e00c801b08911316225864889873eac316843f077512be63a87930f220d42256c0730faa072a0bccac302f10d0e63a83ff12fa28c41a142b98572401a064c4af107e032406784ac87c73ac41f144b9982a16f2257c4af108231d2257c91111da31d46208af1019a07e438888e4868731d46208af1019a0d0a09ec95f17222c9409e8224895b31d462082f085ef31d4578821d05e10a9663a82a505ee04ac18744a98ff60bc2253c7db0775129656389ff138d128e436831a8943081c17c449f8d060ef224ecfb3088512663e587fe891b05ac0b483548913105c63a447f870204b2221c3a108850d165148344880f2bdc2988b85080d05be63581af02de17ba239ca1b17c111be77b883b09450ef63248641077909be137874087670cf41d9446b8ff62dba232c32d1dc6017a1cacfb30729118e2b284b487d30fa4639445d8bce0a32228c95b145e056e570815a868b2b0c1a242bb9f6a10fa046c91912220aea043c08d010d113e06d846a8637222c18d888888931c2c353444798ea28bc32a44318e4610f41d6442998e6016c08e84310851111619d8736888719241de843d8ab63f221e6c20919da0f3202acc6b059e01520c9c193073d10ce1c0857d0389107644585db0e8502c66388017002a046c058441b8cb6118c1a3441798821e5a12bc2570a363aa40a843b581e60bec15d4339876a0ce20e3c1c718d90fce3ff8741071e0fb613783c887d311f42b343e59c46194421c43e38fc218cc0f24351888e0d4424843dd8f8e18cc1bf43d582ca1a2a134c3d507da09a21eac3e307d10f2677b87c6877f3c0439f41e583ca146c754866286230dc43e583111d2506b627781ac83d70ccc0f543bd9fca14721ddcfe50bc90eb67f28504874b3f8c2f241538d92054a1d0c6c91f9d0e763638152872b1b1c7e742499e3209221c7cf190f81037e06f8eee871b037c778400b81be002a1c3c3dd098d0dfe1ee84c886e30f74776425784ae11421afc257098907960f28450853b128414e425984b231d2088c69b02210a961528c74805700ac635412f86e2) (ReplayFast.packedGroup 6 0x7ec02883af15e230242ef802703e605942fe81f5039a124406681d50dd2108c51886f303f209c43ae888b00ae08440c7815880333ffc01c81ed1dee03646358c7115e21b14707835f1dc60dac7d58f2304ca31b42e881fb1f82037c809866b003a08ac754903d0776156c3e583f30ffe1f1c02f8fb3049204041d0844304a6401c1a984d101ba117400c86570d76065210ac1fb18162bc42004039807231d209ac713049500e606c8c09026a2b2c50d80390e222bc4028823f03fa081420083ed0a06215c42c831f0eba19fc635821102720836307874f08421302102c7110ffa07e418f8204807304d450d8459159603646048fab0ca242847e08c7118da4234707835f1dc60dac06f8f2304ca2bc41d7823f207a100420985e318d604e42e883d504560b3c1188ef71c4612fc05580390fb23aa40f5843907ba1c5407b85950cfe3bac02f846f07be0fcc08086d108fe0d8c74a82530ebe3ecc1a98369219215840e49008826b03646368c730bbe04d4635813903e6050a0ffc7fd04d1050e0288af10e2230241b386f3109a2444334872d088e0b3c3e887d3111628c411b82f1031e1d7413881f911521664108814302b1023e04784b9042904d6636813507aa31aa09acc6d18e20ebc81e8e0f06be3b8c1b58fab1e46099463985df1ffe19448508fc1211a037c77b8ea90ab63bac02f8f010d26094c3af835b077a31ac09c822b059e17f471183bb0d1e12fc1ee80f7020211fc80390c9026a19bc1dc843c83e7009c0ff41c99c463f0438f824081b331d43188c0920263eac32890a11f8231c4636908d1c1e0d7c771836b01be2bc461f8c41207a3c8c13281c9038208d432b8c6b02721744167816507aa08ac77b8e230de6045c75481eb0d260eec77582530ebe1ffc1f983dd06a63ecc080850b06d20fbc2dc86bd02ea0a345658a1b047e0ac406c826b219215f41c08b6716aa2d2412a84bd097614fc20d86b10dca0c1c48c81b700de180428c81f30a5e168c10685aa84d7404c11a85b90a161bcc32b90a1211a09ac7fe85df014e1c6411781fb05d60a1428b8a51111242dc584837a851b0f540b282cf027242848468c731ffe177c0538719200e08bc0fd901b050a222437087d10836143c09d90c884d74234809850b07de42842dc86bd02ea14b47e08c7102021aec803901b0cc209ac84a853b2152179c7ea84c708320a320e4ce0f06be3b8c1b58fab18da31c46208f2304ca30fc81e90130ca23f0406f8c6b0ba20b3c0b283d504563bdc7118ea903d610e4775805f07be1ffc1f983dd04a61d7c1a98fb302020da4268837d0562072406e90c90702095425e84bb0a7e106c35889190dca0c040db87d3052d07267d58f2318da17447718e0f0ca207ac77584390ffe0f740808fc120123a540e4824086fb0f54379822b02ca0b3c09c903d181231cc7ff85df200e17f406e90c9003a0e041be825508fe106c29f80f712320d74572831906021d143e982da887b3ffc80990a11f8231c484683bd0e8213447d980dd1f92401c3ed801b098e063410a41019f820e3c2ec810081bb404c850901b09a603721efcee307bd07be16781ee87bf1ffc1a640b9836602e42f4429183f60ffa05ccc71052206cc05c814c87b318c43014261892a10f20cad08d0a1a0fbc8508261032a136c207412f82fa11d4097419b9436066a15bcc73067a11e40c4823b08e9096e15b85e304b50ade635855f05660adc39c436b81be12a2171d013203609ca0cbcacb0daa1e340cb419f8cde0d8c34782e30e75012e1ef804a832b4234306855702231af43308175212a14b42f384fc80770b3c09c81ed0bbe091424085fd003e197c0ca811104ce067c01d83d901ca0d2419d84e306d61564217425994360ac412c44818bbe09142fe869a88e71f74635445da14242348139029046a116454e866f1ffe14c2113c0cf109e089a06ed08d0d7a05d41f785170a1e0374337444b81e612541ae408f86d2134428b8135011e16e216dc76905b6100a210c2e30eb1090670782408833428484690bd09f6103c13a801b07be19c42aa43ed97c614da120cee30a76132400d87b704810ef632483bd0992006c3db874087670bac2f182b48347177c1ae85fd048a0e0c06081a285ab383c16a404b80960eca16ace2305a909ce286866107de09ca120c65104810f960c6851a8777383c1f242b583ee03042bf82b486eb177c2b943598c92146a1a9c72308620f8431f434d8e7e0fb4124432fa0120982102c6cd04090c96315818501ee0d1a18bc55709a61af422c850d0cc20c5a139d09504e50c5e1f78534854f0c9c2ab84d30d7a404c22c84d10aaa198413a909507de0a9a15fcc3f039909ae850908d2026116426882be824309ac0904259840e096216ac651048109ce27982730a4103ae07580d3181a0c3c37585131a620c5a162c4d120360fbc26986bd09e20e7c0f083510842430426a90950cc20d642b38156857f15541f7866104ea14b484a871708b90a9e139856309e60d4a11dcc7307f60a9a10ac4d11ffe04d428b90070b721f6c00d8156834f31041ff41a58bfa068a0a4c50d0cc20fbc2824135a026134480d84d30a2d02863798c7115c21f4c197897f0b75013663a8c0d0b6500d6277803518d60594345403598d631d401a86b718162bc4050883b0dfe31cc0b380e90de6)) (q (ReplayFast.packedGroup 6 0x383c1af8ee301be095c02f86930ebe3bac63685d104be0fcc7d98f010ca2388c1bf810106d231c41b5826504a60d4c0008081219212dc002908d036e3aa40e4900900760c5a01cc2cf05f600e426f81b70fc500ee7fe85df048a17f40d74039816203040f7403798e2001409a8001010243240798cb1006e3a52011cc6d0c6230fc1ec8023219231ac74a803798da0f542e8903d1e4631c400084b7000a286c60686f300723ff42ef82450d6206940d1803705d500e68468c711c1e0d7c771836b1f56099406f8c6d1c4619440f5805f0d26094c7e0875f1dd6097c1f983531f660dc477b87c702020da40028001200e0a9c75481c8806f2b945288a7c804731c4000808118d500160008c7318e2091400285df18da12dc3588c6b090217f4030401f870218ac1ae4019859e05940d5400598ea00046398005067a31c42ef8c6d0b0612dc1b7824508f21ac411d8037035e01bc00c805307fa0e9c00f401998da00046398c71048a12dc002833d08f208ec0d7806f0d6200dc1b785df0b06039400c813705ce138c1d185070411007e1c9820915ca25842f6401998e201d40d9400598ea31cc2ef8c6d18e200042c184b7048a00140538c6b02720b3c2fe878101f208bc0d781fb050a01bc3798c0d063500160008c7318e2091400c802718da12dc2ef858301ca31ac24085fd023606bc393806f000a0bcc0f981e70c3200ea002cc710b0621343798c0d12221e8420e814b026606cc00f800507f20d5a00ccc7518e60064053800118e2091463684b70bbe160c635813907aa0b3c2fe8781045e06bc0fd86f3181a0a14037831a8033000463684b718e631c412286b11ffe383c1af8ee306d63eac791826501be194400c8e2303d6017c349825306b63f043af8eeb0bbe0c9c8468c6b01020f5424085fd21923bdc08d81af1e0201bc35c83bd20260ebc81e80390c623a541bf8101200e406c16284d30d761af432280228073303437980e50b06068c3dd81d515ca0c6c0a582dd063204cc25681b303321112011c0b304e5008619b83ce803331b417d8c7100e231cc2ef849501e600640538c6b02720b3c2e1822f0086042200ccc6d18e200046398071092a0bec00c8c6a803f31cc63881b306921de41e683850706046c1cb80bd0526028c14e4019896e177c6388583090217f40a0811b0ef1000663582cf18ea31b400c8af10002007c0cd85e30272302420081fb046202ac2af816507820fd450d8417109e0f5432d89190de62b2c11f8403032e16540ee88870fa2146200fcc6b18da31c463985df02ca0b3c0008c7515e200841ea826d03da0bcc0f987c9003e1864310811c804331cc2ef8c6d18e20004635813918ea3bdc01081430566015a010ce0f06be3b8c06f8c6d18ea0004635801918e2002415b8ea90ab6017c775855f06de31cc1d7903d21920b3c0b290130bbe3ffc09c83c10ba20f847e08f23035a1a4c27f835b1d2a01a40a887c707e6127c088858b0d761c7c32b8495017100260b2836f00de03dc2fc400198da31ac6388c7518820f540b282cf003218c4004871506f21eec0ea81f503ee0c0402287d3000100268098c6d18d631c463a8c4107aa1bcc010845914360064318802321920ac41f08fc11c1e0d7c77180df1e4619441158e2303d606b427f805f0d263bac6058139059e157c0b283c11dee0dbc6168c37187e40f42e890a1211a3aa41dd83f30d061c8c2858e9507a61c7c1d3858b00120e940e985b9150a145c202840f121e1b6c34880d880030004201402382ca15f416484bd09761ac4372800d00890086638801907c23f04707835f1dc6037c6368c7518d6310479186510c6208ac71181eb035a13fc02f86931dd6302c09c82cf0abe05941e0836f187e31cc7ff85df08f20d6c2fe80230de600e486480211d5210e2010cc7118ea31041ea86f320263ffc6058ef7207a3c8c31885d121423f048468ee30f8e0fcc24f84d100420fbc3db86bb0b160df4803823505120a32088d08d09a20fbc850845d200e16e480d811081b308fc147829680471bcc3188c0b0e1e1c5426e846907ee2b9432e86dd068e100c18a891905e60a2a010d08d0046008405983e4807331cc19e847904760dbc225812f036e0c9407b891905e6088423483fd15ca1b741b0401998ea036401c8c6b0272006463683d501bb1c445788acb1812286c11f805107fe0a441f6850303fa081442b8859063e1d7433f82110419006601c84171f823eac707835f1dc6037c00c80391d2a095c02f8f230d261d7c6368c6b0ba23bac0b28c0b19622bc416784df05f6097c1f98fb31dee3c043288e2306fe04041b48c7106d613e412983530c52213c0fd862b21920ac409c8acb01b242848468459047e04d414b819b080640f433f85e31d521b440cf81c9065d00e606e801918da31ac01c80d915e204e463985df18e20acc0b282a90c32188413687c9024204761338c73109a302c12186ff079607642b4811d085e0cec21540dd807231ac00c80d9027231cc2ef82b3028500e66368c6b0ba23ffc00c80d91f5642847e0908d1c1e0d7c771836b01be3c8c13283d50c563bdc8648e951d521fdc0a88eeb00be0f7c1f987ff0f8e094c24f810106b6401c80983af09a2406c81e84d308ba0fbc088401998ea00e406c821518d600e406c8c7118da31cc00c80578e22) (q (ReplayFast.packedGroup 6 0x310412381bd0ff61ff4250408d9faa3f5c089819d0756185464040438086000203ac4b7083d001626480048087010c2c24061875e31d2021c04315e231d202ac75f1ffe3ecc24e8074808731ac0218c750c6220ec1198c6d18ea303441d86f302ca0b3c43886e10cb5013663a80c7145e30240de897d044a0194570895f17220d5409189fb054a1c3c030404398d631b41ea8c6d009a010c635404d98d631c463a816515c231c44be883b00ae01545c8857a808731d441d804d18e630346368165076a1bcc02190c9003a0e0412a84bd09761ac400f808d15ca1d1418085f70fa60b6a021d03d211a31d441d804d1e463eac707835f18da3aa42ad838d095209941968693073a3ffc1ad8165076a19441dd8e23062219cc24e802b07de3ecc0218c6d18ea20ec0268c7300760b3c25f4043a142015c02a80430e0a3f047e487db200e00b435e81750a1e404c80d408b8c92147203dcf23049a0f5474940759f92023a034c47b05ae15d2032caf1027901864fe829f07f2088a02bc83b181607a42f840558f1a1b4c2bc8919011a1a84161404982ca019201fc97d0e6100ee12281290d6100c63b18774805b030c269402ba0261342010cc7115c21bcc4af8a79122221341b382f5041e1ee40504001800231d2003c373000e101200dd08d06c61c141ac4005803609fc1f54001800a0004636802b18d600c401081311436080418f83fe804331b40008005005631ac018855f02720b3c0b2802d15c2008450d8259036e1c3c34b83b3045a196a01cc62b007500c64be8c7306ea12340c48af70272177c2af833d09c60b3c1e0804303820ca2016cae1145e14ca015c001000a31b43188c6b188208ac0228375009231ca010c0570085001663a8021000a31ac620813901b900160168c6d000a31cc63585df00562e1439b833b0ead00ae0008021005631044be8730805b31ac0108c6d0002001462082cf109a2444639802b026225f409c84e7041e00b457b85270b1a111c1288233146209c43fd818f11d223d4203830508be018439b402d80422444426820f0de600040a787a115c231b40028c6b02ca31041678c73005604c44be81390bbe00b406780d115fe11ac1388b85061600c428a87730d7e0152016cc0d061e03ac29c402b804231b40028c6b18e612c40b48551082200e409c8c730bbe244442682cf0116029c1178285041d00860008c6d005600846358069196225f41ea8165059e04e45658ae11436080460682590e1e1a5c27b867f0da208b4016865b09be07ec1758b45007e17045f385a3094a28042b540699c1e0d7c771836b1f563c8c1328c6d000231ac1ea8ef701be008400282cf02ca01a408b8693073a19441158e2303d63bac78087411f660e84218803b219213d481e85d1159600ac8468ea907761f1c35d860b09863a5416a9009054e01ec7fe40218002008431586190c4231b40028c6b00562b84379897d02ca0b3c09c8c730bbe257c398839105360f5c02a80a7045e0a0c21440219ffe383c1af8ee306d63eac791826501be31b4328800118d608ac71181eb00be1a4c1ce835b1dd6001401d90c918e617440158327211a01d481e8ea907760fcc7d9849d1d2a0084083860b200e183435e82e280f725f40b282cf0272177c25b8c0b07221cdc1e98055066e05840e0868f014e1ac414f81fb045e075420a40758e260d12015c001009200aa034c13909b20ee4016403b82ca12dc0b68389007500ae7ff8e0f06be3b8c1b58fab1e46099406f8c6d0ca201a471181eb00be1a4c1ce835b1dd631cc2ef8631000a12dc63585d107aa17f477b8c3f1d520eec1f98fb3093a118c8648e950996182c8038021207a183435e8631064e01d4809901a8043059416781390bbe409c814823500f610ec02a855d0ab20f9c20d802b004101d6846814880d331b4318822b18d500be017858680ab0594167857100aa19dc39b406182c205da002c00518e9015e6058ae112be286c14a402d959625f4206829f07ae18240ed8943137600b40da400580020014022cae1006e010c373870f0d2e1e343c3404398162bc44be8b9115c2257c13b813d0de6087414f89fb0d2e1a5418781b5030e2a0a016c78f005900ee1c586430dc900e631581f2806f2bc4228821d0a9500b634a8126800b31d4000802d006e18c4002884d068500160168c75006e31b46358139000225f45788b910c622db40b5869f1816001407982cf00aa31cc0f785710bbe07ec570895f05ee09dc09e869701fa17844fd403798ea00b40008c6d006e21346208342806f08ac635402d98ea000463681d1109a04c462082f68047156427284eb0176147c0d9400581e631ac0f7822b03f6165a000cc7518da00040118c6b0272157c638800900720014247849302ca04e423984cf0bae177402d4005800a286c6368001004631ac09c855f059e05946388009007200dc1b7858300760bf41768473099e175c2ee81b9005900ee32d802704b60b1a01cc0c1056a082c2f18a3305d500de6388c410c6200241b78165059e12dc2af813906f20b0c16580f50d6200dc17e857f06960cd4062814d0fce0f6a01bc6b108ae082a011cc7518da008c0b28c6a8047008c620800518d604e406e4023800a31b463583d51dee00040118f23143604d4606903d006e3a5401c803b047e096201dcfc11f56) (ReplayFast.packedGroup 6 0x257c1e383c514f2072c21d805a80873f0424f85b90d7a02ec85083390e7a14240d9827b086a077c1f383ca8077423403d864900ea0fbc3cd8593005a406c35e80bb01024284330873d0735002663580bd0036024c1b78479001242345708fc120261adc7ff8e0f06be388c3288031071a12a481e8f230096010c8508c6d1d5217441dd806d005e1a4c24f826304a601d41f780a7207a02f400d80930012423435b8fff2026010c75483bb1c1e388c328803106be0e3463685d100da12a4791869304c62b841298fc1005e127c03a83ef21420f8406980790b261e6c00e400998d642343798c1518ea02f400d80930dba404c1b786b71ffe06f4707835f1c461944018838d095211e481e8f230096010c850803b07fa0c8c7e08c6d1d5200242e883bb052601b401781bf0d2606c4201826302a6127c022807502ae103c058403b817a024c02190a1003611e41b7804b211a404c35b8fff18ea383c1af8e230ca200c41c684a9207a3c8c01d8fc118da3aa42e883bb00da00bc349826302a6127c03a83ef014e423400d809320260f8435b8fff207a034c03c80990b2502c61f780b2814f055c05c4099803a1e6a021c043003501163c786910ccd00ee00d847906de01146368165048a119c3a9803b0d620f1c1508098812731c405e80b7003631d401b837518d501e6016901b0d7a029c0ba86610a5a08d403c866f01610206049853d2142150c193808081271fac296807903c20d44352809281870aec15c407188b201c205ecc730d6d02ee0ba84f1010301e40408146814f14f42a1807904ba029c1a840b9881e02ce2dc85230d7a01e40ba80b18102151a053c08101260c9c85085c8811f42f4047408d898e03b404640a398ea032c11340a198da0ccc1f14093a18615ba047d0c30881022e8608386810343042b7407da12a158a03dcfb5074101e6864839e80eb0d6c2684071875a1432036c7cb089901a662083d8803300646354061833631d202cc3ed18e9015e30c806880ab18c41b64049809231b2026c45304260c22021cc6d0b06091423c836f067a157c034800900861abc233843701ea00ec358857f00da01e415081f10b51010e63a8a3307f60a4c2bb857f0bc61bea019ca3314521932018c1eb18d900be636835f1d52156c1888f2300f619ca015c1a718e9006e02181ed18ea006c638897d000206a4570804303f630343798b910b5e03541cc8a0108161b4c3c684ab121e245c190401d98d631b42e88ea91d2a3c8c1ea87de8037006c35b80008037006c02182b3008607b400e401f806600ba00ecc6b1e4631b4707835f1d52156c1c684650d263eac7ff80010ba2007400d804318ea3a540a887cb0ce612747d9863103f62bc41198be5181a00ac81e84a904ca0e741ad801f03520ab415190c90de6042c0188055008607ec11980010fb63f247e08873009901568098110806331b40388001008607ec2c180930636052c43688650eda00c2015c5850001007e02181ed18d6006c0218c750c6200040fd801f0e1e1c341038c0d0de608cc2a088710aa5007e00f8043003631b403781b7000231d431882a3003a07ec60681bd0de6081c2a082330056000402181fb0de631d4606812b10e22222015c4710b12071c18d87d50145007e02181f50002086410d801b18da17447918e0f06be3aa42ad838d0ca2388c1dd8311089a1a4c3398fab1f660e8477b8fff095209941ce835b18ea18c400e81a9055a0a8c8648c7303f60304149801f075e31d200fd03d048a0cdc8508425084e2bc4605805715a2124474a861117ca423426583a9003e042c21f90290115006e00d8001011d006e635804303da31b41158c75181a31b4000816500861bcc015801b15a231cc10d8217043201540fd82a10dc205e443883fd09ad015620d83f7081100ae000805718e9006e0008fff1e463eac707835f18da3aa42ad838d095209942328693073a0d6c32883bb1c460c44339849d1f660e8400d401fa16a42dc02a8362803731cc015800100c240f43798c75181a059400e90c91ffe010c0fd81f503ee046c809801f008607d4000821904361bcc00e90c91ffe31cc38a80f700ea1ac4308829321420cdc241801b084e1b4c44b878d075212aa00fc34703aa0d7437085a115ca21c443788670bee135c0828a330906006c00f90a080ab14a402c401f808607dc0fa8001042e07ec3618075035e106c39386e110de219c181401d803a31ac021820318da05f42be862b0702000409680c9014d00767d58e0f06be18ac050838118e6112c711865118da07ac1c684a91d520eec188844d09f2000481e908d1ffe010c0fd83bf011e0e74791835b0ce601f438a801f15ca123c2498c6b202631d40de870f040e1c5404786f3181a05f43158c73010201a43b590a1008a0dcc36e8fc100aa100c00e87d30aa6184c30380a280fb000431580a1070231cc22586511c1e388c63681eb1d520eec188808f1e4619cc7ff8fab06be0e34254844d09f20efc1ce835b18d618ac050838118e6112c000808f0de631d4606817d0afa40f4846804303f63eac040806904aa428403e84bb00ae1ac48098045003e1dac7e08ae5091e124c1b98055003a184c092815512320fe42ff86670eea01cc25140a781ee01bc35c819306c9028e434849a8143161400040438002010c064408f98ea)))) (q (q (ReplayFast.packedGroup 6 0x16fc009402b800231ac0188689019a00e401780cf0056178c2df8766805700046358139010600cc2bf80bd005500ce00f803e806300bc067806c805f31cc0198002803f00045c2830b008e0392001cc6b003e18c4017800318e601cc04e806301d20214043859b19da31b41ea816503aa185c03b80ca803f000c00f802f006d007e00182df18e602a40178041027211f407383e9065603fc19d805d008a05c401881b3003d00c6018803f18e100be01782bd000631cc00e82ff007a07d41fb869b007618c404e8073068e2464021815b18e100ee0018c73003a0bfc15e806c805f03a4001401b8d3a00bc00d4013819e0074033400d8026003200ac0cd002900d616885d2806701bc0004031800600cc63a4027803a009a015c2d10639002600e83f4800f31b415e8163000e002431882bd01a201b40f78c6a8013001c0008c6d00120af40b140098c4e31aa003c00105a200740668095013602b405a82bd02b616fc003863108aa1d9c2f18c6d029a31ac3d484ed0b9e02fc0c840078002034c068800703f6194c6364007801216fc15e83f718e60334281815b1f8231c437980530002388c19980d3003a3b8c06f84a91ffa404c04a80ad016a034433583ff09ae11dc0428c6b0bc6423400e8f2308b21f9c35484ed0abe15647d58265000e046411e87c8800f19ac81e801d1dc63c8c37980cd1dee31b475485c705fa0bb403c86e1000e09f4288805f0b4a02343a090a10d2613fc01d4009857a000406980cd012a18ac0048035018a07ec24b85e305d1002606886f301a6000431580d5057a0fdc05a80ad012a388c0ad8c711f823a4c8098ffd18e61164199801d1dc6037c79181e5035a017c34982530e9231b4791801d1dc60ccc06f81e500be1a4c31582d100aa31cc22c8ffd2026194c015857d02fa07140fd82eb01923bdc0558347059a178c81e84771d520bf4292908d0cc615242a781e306e60fbc00487c7050e3eac35d86230062012429d86bd00fe1554278853d04ea022c03e808f009503562d881d481a70af40b1404b86a2012a068c0e9000100d60b9824e803b00d400e407580ea31d2067ca1b18e903366068c748043008463a403f807e31d2034c06918e9032e1078c7481930afc63a40c7868a31d2062caf118e9030e1d78c74817b0e4463a40b995e231d205bc6b318e902ce1bc8c748163087c63a40af8b8231d2055c2f518e9029e1868c7481330c4c63a4093909e31d2044c85318e9021e6168c74810b30dc63a4083800200d40fb877a81030cc41e7407fa02611643e1404798d6011c0d0400f801e00441c580e280af01fc63a884f00ad01fe03f8c0918e901fe63a8ab715762bc42434019803231aa03dc7f70b4901e602a80a1027e388c332822b1d2501de638897d023e01da03ac6f305321aca039cc3f18e9019601a806508c2178c1f8406780ca019c230405580aa31b2037c0a9006a31ac167813b0bbe009c2fe816e80db073463a406598ea07ec2008c0c80b728a463a4057876e187202ac5d118d5014663a8af10802122430b4015890e014430b400d801a00540704053950a2b5416c405198ea30340ae404585a20112019cc6d006a0b440548027026e177c160822f0066021c02881f705022bc4029803505a20b040fd8c6d181a01bc0bd81cf0de61b82029c0c1066e0ec427180af170a014c1e582ad02fe0aac19f85ac80a707ec60686f30dc10146041807f045d013e01a801c806702140194019808e075c00c4037806a31cc1f482ff066e0302019c089045d00ae0f6859c804f07d43c1400b801612a422d8ee301bd0006000801d8006006c00e84e918d9007600e8c7118ea02dc01b401d804e006c001854f18da10cc25d801c804f013c63a88410006006c01580270065013e63a823918e5012e12e863103c101263cd80c3090a164a022cb85063900d601a8c6c8077127c01d404388fa169c1fd878902361ba4078846900e62b942fb403b8e9202c2018cffd093a17647fe8c730b7213142a68340805f0f5c02785a28053198c004400584f2001200ec0030c56006c1bb854f02fa31ac38085b501de1b940dd80f50e5d002624c826f07920e3a001c00118ea000c11c8c7300362bc4604884118821bfc23c8233055e02ac47681ff17d201443888775095e2e2c23840038b0a31ac35b8c7510762bc400480f3182a02f400d8479067a157c02b801d0c62188402a80c70922033437f842d00a628c45f48be504c231c45c8897d06260d540178adf15a600a400d855f067a31d45788003065204e42714029805231b40b2804905c21cf4280850905a606ca014c22904ee087403282f70246062c07d810300520be43d9814503020452017c01b136616ba00ec009045631b2004cc6b012602f400d847906de305463a8af11076002431886ff196211b4247908d0d6e0cf402a8053085a186431090131ffe383c1af8e230ca200c41c684a90de640f4791855f009606346368ea902ca17441dd806d005e1a4c13181530086383c05e801b08f231d419e809306de0024318883b182a2bc402a86ff196211b4572855f1c46194475483bb18da17440178f2300620d7c1c6806d0d2612a413181530d6e014c025818d20260f847ff903d01ae007406980d71722257c34a829f12fa27ea00ecfc100760072021c1570e920fbc0218c6d15ca) (ReplayFast.packedGroup 4 0x31ac00c806d03dd004600680190002189c635400d98da003417281d0801b030c000800318e6003404b83fb000e060c008806918d90046001862b18da000406d800f01720052006c0030022003400b8002802318ac008400d800231cc16880a9004e00340014011800231cc00180db00220e2c0878c6c801b0004318809d0a8a00342b2401780ae0e040638c70801f003c0678c72801f003c0678002801f0004315801701d20af402d800f002231b400080c10c5603a416880cd004212fa00bc05b000203a40af862b019e000a008c0010022005c1c485ac800b001422440239d5202846358e9518da3aa42e88028803f129c038401980061222009c02f091200042b68c6b05be12dc0b2802f002618c4227800d003207ec0678073019a135c00dc16501d207540f681fb0de602bc00d8075016e16ac0868a4514920d3a00dcae515c231c40b3811b0182001c03540198c621a22009c04f005e31ac09c80cf000200640b284b705be03a401c83d5019a00ac638858302ce00c42df806d014600cc356846100ca004c26f80890bc6027c072891905da1d7411b801f004613b40d7811b013202440408b17006a15a413f8773014e070c00d84cd0dce0f0c3b04033819a0142018c0cf00022bdc2bf809f00c900ae63580cd000200bc09c82df0056)) (q (ReplayFast.packedGroup 3 0x1cc1db8580800b000417781fb01d240f40048631000900263298c6c800b00040038003001e423477b800d1c460ccc00582ef1e463eac132808901261d740fd801d1dc6037c1688055019a16fc030829718da3aa428180590f52178c6358e950fee008c03d86890026196c2e783f100120bfc33184650c3218848508919014a00147fe87c7069a06341ce83950022176415d8fc10d762b845c8895f0d2e02c402689fa8023000c253801f0b260fbc0168010800f001c00081850bdd001e0618c6d0002003c0b185bf01d218ac06a817d002a0f4430b8b67000e0092008c6bd017500366368001001a036c00780110c62) (q (ReplayFast.packedGroup 1 0x400382d101d202cc0fa809d0c6218940398003019a003c00284d7001a31ac2b6801a8013003c1ff8005800a0004636856c800b024c0038003000a) (ReplayFast.packedGroup 0 0x6368c6b00060f5400c800309660002001cc6d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080200000805000a000000000040020084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080200000805000a000000000040020084000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080200000805000a000000000040020084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 101, 114, 157, 159, 172, 174, 183, 205, 215, 228, 231, 235] 0x8900080200000805000a000000000040020084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
