import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18c7112ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a815) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a23346288d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18628c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec59893) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12620c09803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x87)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446784f)) (.fork (leaf 0xde1b43584b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c457831) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639c71863)) (.fork (leaf 0x1a625449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bf)) (leaf 0x2023045f8a1)) (.fork (leaf 0xfa1742d81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b45282d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x1ea2d452895) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xd619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a224446889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x79072)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6584f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0x20220438861) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c456831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ae35469893)) (.fork (leaf 0xee1d439863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea394628a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822f45a89d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b7)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc21742d855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x15226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452895) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x13a26c4a81d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae34c63857)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc568a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10216d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x16224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1be17c2d857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5d03a)) (.fork (leaf 0x1622bc558a7) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e634c59873)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19e3346584b)) (.fork (leaf 0xda1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233448851)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x105145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x18e31461883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e460881)) (.fork (leaf 0x1da2c45682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be344678c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1c61cc35863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102a03) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1541a815)) (.fork (leaf 0x1822c457891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da374668cb)) (.fork (leaf 0xea19422825) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be3746d85b)) (.fork (leaf 0x14622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762d459833) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b3)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x15224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2cc52895) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2744d895) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x18620c21803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca29451825) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d432835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x5702e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3345686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x202304588a1)) (.fork (leaf 0xc21742a81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e478881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e88d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x1a228448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x2023c440871)) (.fork (leaf 0x17e2ec5989b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x20220430841) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762d459893) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2744a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17a2d45689d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bb)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1742d855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc78881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xe61ac33863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x19222424809)) (.fork (leaf 0x1622bc56891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1622bc4782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6584f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xea1b432845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043e861) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1da394668c5)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0x10615d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13e2744d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc32835) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xde14427847) (leaf 0x85)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0x10c163) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xce19431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43582d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6985b)) (.fork (leaf 0x14624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45582b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18ff1862e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1a433863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x13224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1cc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762cc5583b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac3184b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ca38c62865)) (.fork (leaf 0x16625c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x63e)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c63867)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235469895)) (.fork (leaf 0xf21d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15623445883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2944a835) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e434839) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x16228448889) (leaf 0x134838))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(finish h)⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f821) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc578ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1e638c39863)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346588d)) (.fork (leaf 0xda19422825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2844f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646a899)) (.fork (leaf 0x20220438841) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822f45689d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [49, 57, 113, 121] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b9)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1da2b45582d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722d41c835)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xe619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1822c4578ad) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x202384688a1)) (.fork (leaf 0x1a224447889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x6604c)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xd618c2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432825) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e879) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239462865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a899) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b234464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x104a07) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457831) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639471863)) (.fork (leaf 0x12e25449883) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b435865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346588d)) (.fork (leaf 0x1ca1d432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63746d89b)) (.fork (leaf 0x18622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b5)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ba2744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1762744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e3346588b)) (.fork (leaf 0xea1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16626c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e470881)) (.fork (leaf 0x1622b44682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233c658c7)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc54831) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca33462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1b432825) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2844f88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x12622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bd)) (leaf 0x2023045f8b9)) (.fork (leaf 0xba16c2a81d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc70881)) (.fork (leaf 0x1622b45288d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11e23445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20230440841)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232463889)) (.fork (leaf 0xd619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b875) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7506a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1b432825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c841) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde19c17827)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1da39452865)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d857) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2744d88b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xde1b435863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x106605408))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xba16c2a853)) (.fork (leaf 0x1722d454839) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c718a3)) (.fork (leaf 0x16625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xce19431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xaee56e8ad716790ae6401880d04d22c9a15bc50b170a1402159c2b30d0d09de59482771706096a15ac7e70c421992159cbc30d110abe5798add100e2c22156ca2b180e28ba151c61d0bd50a7e28f829d839a141a14dc7730d6d0a4e28f850685170e3c5c88390850b2c9426f819485030734286427d9656222c5fb888884f33f840ab8fe284db170413642738f021dfc08e42679212099a138c7d117d21f5a137c68117a21a0a136c8030c421a02135cba307f909a659481df04b5099e483811c8337066c5924265919a233c59e42638cc62f443304261917e2fdc45e425f906a2b144fc425d84ee2ca212dc27316510966486811c84af055c2ab4255932e18bc3314241964a043426b8176847b2ca414481d504f108ee59286d70e7508e61e683c9023d08d65388a73032b0654592423395d62b0c5318b0084631e64114422d91822fcc462422b93ba277c08e422991a2232c09040e181c2274c08e4225889a150428042238a8a2c9a10fc95b043d08861af83610235087e4af8120843b2c9c2a18095047d084e2a18500841f20cc51d89fa841b23b4478811c84130d3c1a6811a840f400c809417982f238da102c1791c69080e0bc8e32840305e471841fd82f238ba0a1c1431a8507ee0a18d4083f3050c69f41f7828634f20fac1431a75057e0af8d3483df057c69941ed82be34c20f5c15f1a5d07a60af8d2c82c3058468941e782c234420f2c1611a1d07160b08d0c8387058468541c18016340a0dfc187196506f60c38cb08373061c65741b7830e32b20dac16b191905ee0bd8c7c836305ec63d417d82fa31ba0c4c17d18d9059e62f818902ce31420d7c189189906b658f82fc83572c6c17141a995c2212451441a7964a1d145e3874283230d5408d418f906228ec430418d824a17dc47b85ea82ff393c4258e5082f338ac0008e2c82ef0644592416980f601c20b1cc85190e022204bc097164d058668381271a11057e6948d2b021f1b64592810f164d057668a8b691a2d050e69b81431a71026667a8cf316c63332005c00b19c233c2005c18d0132061c65a8185194e05fc649817b190605840af816302d205dc0ae800b2022403c609400b801630820aec15d185d05de0bb8c3882d305a4623416382c6315a0afc15f18cd05860bc8c748133061c0c2816b02f605f46648ccb197232cc6518ca5192e323c63e8c6f031e059c0b08c4f18a2312c61f80991879063e62f867b18b506360c3818502d6337466f8ccd031633146598ca5191a32145ab8c868317333465b8b61197106260c48c3b024630f20c4c161187d061e6548129195506160b5817f192105ae0c2818702d6059c0b08c6118c6316c6278c51189630fc0488c3c830f05f4638418582f631fa0bfc17f02fa05e4639417f82f632020becc69000631aa0bdcc77024a31e20bcc15f02d631920afc16302be31520b1c16902c631120b4c17702d230da0bbc17702f2403c8068c1082f3002c60f417782ba30b20b5c15f02ce314a0afc16302be310a0b1c16902c630d20b4c16902d640348058c0e82d7002c60e416982ba30aa0b3c15f02c231020afc16302be30ca0b1c16302ce402c8048c0c82cf002c60d416382ba30a20b0c15f186205840b19007200a30220b1c00b182d05860ae8c2482bf057c0b09009200e302a0b0c00b1831057e613815d963e308a005cb1b182900260048bbb001505660048bb90015055e0048bb70015052e0048bb50015051e0048ba90015001e0048b8f001500160028b4d000d050e0028b4b000d04a60028b49000d000e0028b47000d00060008b450005049e0008b43000504960008b410005048e0008b3f000504865908b1d1671047e58f8b1b166d047658e8b211669046e58d8b1f166504660058b110011045e0058b0f001104560058b0d0011044e0058b0b00110446583800a82172bec005410995f2002a082cae5001504064e5800a81f7217c00340ef90ba001a075c85b000d03a642a800681cf214c00340e590a2001a071c84f000d0386410800281bf207c00140d9902a002a06ac6e7000d034e371800681a31b8400340cf8dba001a066c6db000d032e358800281931abc00140c58d5a000a061c6ab0005030630d8006816f186400340af8c2e001a056c611000d02ae30780068153183400340a78c16001a052c5d7000d028e2ea800681431744003409f8b9a001a04ec5c7000d026e2ca80028133164400140918b1e000a047c0070b1a0012046c0070b160012045c0070b120012043c0070b0e001203bc0070b0a001203ac0030b020002039c0030afe0002037c0030af60002036c0030af20002035c0030aee0002034c0090aea002a033c0090ae2002a032c0090ade002a031c0090ada002a030c0090ad6002a02fc4eb00110176219800880b710c400440598616001202bc30700090156181800480a70c04002404d859e0002024c2cd0001011e1628000808b047c00240438232001201dc117000900de0578004806702ac002403181520012017c0a5000900b6050800480570274002402980da0002013c06b0001009603380008047017c002402180b2001200fc031000100760028025000d006e0028023000d0066002801f000d005e002801d000d0056002801b000d004e00080170005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xdee70281b083fb111c0fe837b1c060e5c709437b86f63882223cded087f375c21ecdc1087736ac21ccd9706ff36040facd6d03d305046ab41c399f206220a0c373028207d40f48d1919ee070a0a0c1411a910dce671836b9976333a0b1cc4b02c5081e6248162837f081c0df836b1ff106fe0df9000840f081c1b9836b1fed0dce0df8ffe8297052c7dc83731f5d052e0a58fc286d30da47db83731f590da60a58fc0840b08147da83731f5508160a58fbe8407080c1ba8f3a84070b2c7a4420184020dd479c420185963d1a0fcc1f9040205fc72d420186f239a20fcc3771ced07de0fb81f902fe39620fcc3791ccd07de1bb8e7483db07b40fb817f1cad07de1bc8e6483db0ddc73941eb83d607b40bf8e5483db0de473141eb86ee39c20bcc17903d60e5c70d41eb86f638a20e2c205038a0e5c70c41c586f6389a0dbc203036e0e5c70b41b786f638920d8c20103620e5c70a41b186f6388a0d7c1af03f205f468f81ec835f05046a64189831207dc0f581c51a3506260a08d4a82c706dc1b48163036206240d7837e886f3ec45398fb281b32c94400868501b21cf2076c127028a041c0764435800221bc422882282d72ca409d816a8867049403c807086972ca4401834a85a70004169434f824a0d3a195c1250c3a0d3a18fc125012a01c218ec12506550b2651b8a39063e0c720a3c14712d62732157c12500f60d04038418f938e0b22004c009055d0016002818e886333d434b8cf2885f19945e5866a825305bc5b28170816304a405844298002208a0abc15715d110760028860883705642b144198fa62ca2209c7cf1651000e00185d88823051c4e6440b91262caa201c89116550fce09380ec87e3051c21b43e7824a01c201ac1230069064e0c98b2487c312d459743df895e2cba1eec4b1165d090e1218b26848b091459342c3800e0b0a123c247164d0f6e25b8b2e87b3222c59543d782b22c021eac88f16550f4e3ea8b2884f709ec59443d1824a17aa1dac7d716510ece3e88b2887631f3459441e5801215a20bec1e502fa33f4679869719e905f6670817c875f2ca43e78be30fa50c2659487e706110eb63f185ff0ccd0ad62d582b487572c94081819d03350ea66be87511afd0e9e4dd886511890e960048568874725ac4b98b3c874312d4597437f86fe31720bec17d19d10db61b68fd6873f0db47ea416382c632221b4c36919310e764468b2a86cb02f40e98349824a0d241b2439b9dea258477b4399800a047a1cbce11030a383a1cacde31b7e371a1c3cea311a63a921c2c3fb16be10121b1c8030f990d2e31c87cc855709641a5840083cf08a41b181208333066459241c195862af459e41bd867610020dac409084210120c5cb2902760a1c13d418789be04c425c418590122ca41558b2682d72ca4146827482c304ec13a415f8246166a0aec8f711e604720a1c3cb078e2cea005c15d03ce050c0af817b1a4e05840de81b5001605ac0c281871a0634140c581c1197233d43218c868383323465281c1197233d43378c96838332cc64f8cb1198e33646708cec836b06d466081c1013233520dec1c1013206f466c8cef001634120f3c1411aa105766b38d6503ce05746aa41e782f6348c0f781fb037305046a7417b83ce06e40be8cef02f606f466d41b99a0205f46708ce882fb05ec66b8cd50316059c65e417b82ce06d4661416783720e141c3817b02fa0dfc0b3438782c6322a1c2c36919350dfe62c85c318b50dee70e80071c3d0de672e80051cbd0dde7358b2b10d239b21bacf2f138e3cc21b9cb2b1f5229847d3436d9fa614847e8436b9fe605647fa41bf9ff600247fe41bd836a331c0df8369030a328a0dac1bd06d6058c0da436b86d2327a0a0cd451a8e0504597423f847e2c9a1b4cc95012e325a1b2c07d00e10c46595886d132e168444542d385ea0c441694363905e224a1afc9a113362cf21a8c8d506a10d762fc879686a32364090434f91fa17d42f5434d8c3a187c08e434591a62caa067c5fb024a23f430182a2814b2c9439f80cf014a0482187c3430f360992067cb25061e033c39f43438f3a1e841144043964e010c19ec093023d06461a881908493092459343398c72200c3404337877201541df413d827a1bf459443358d0a029c199c69102410cc60e481cb02350cbe293825104350cae0e58070864f115c22a811a864b12f42618b3a814f1a1405386808647146c220850c808708fc12280430643093c08f431f8d4a1a9c59e431d947a28e451b8a3b02421a843518b3c862f3e1c51f8f88861f1cec592430d965e12d45cc84ae8503150c140430b93b60b7a01dc03b023d0966487825886132ca437c877f0f9d0c1e435811c860b3f642a58fda84e32ca43f3827086071f9c3e7427196521bcc310880304e1065e5b681968603360c6cc42539ba6094c6ea42fd8d2a0aea17cc9bb13190bde597844d09aa0b7a177c84914e20982175cb2f089a0ba626b82de84eb09d459442e7964a066c5b7819485c728b45f98a3085c32cbc2568bab09610b7e2568b2e82973eec0a58fbc85b72e1c13a42d796520a9c13442d59dea0f3c77b42d1867e141a167c3ff173e0fea166cec71db90b2e79e81471e7d0b067ee82c0859326ec163c35307f50b16220850284f309e47f342c184f23f9215fca39146e2cf215eca471679) (ReplayFast.packedGroup 6 0x5a6103816302d1026610381630131052e21b814a86d310dc1b44375886e0dd2241c587090512062c384808403161410042038b0a3c7410145b38b0e3d522d8c5871eb116be4d483d6804705b4011817286c70d8c594415382762cba0a8c15102a6046a2d4c2531bc1169604385b50669168e09084a7107e28ba2cfca7305bd167642285648b3723ec47e811c8b33064c5bd819a829b2cbc26f814d05bd165e2e08a7111791656042852f071106f620781bc853b150c14e459399ea1a5c6794591996e189465c41679d9a0b540b3458f894e273c171458d939e129c4ff458b90e216264da898c88bf3a5c73c8e8287ff218c433811c84d709ac1ff400b840e117c0058d690349002e0d7800a8b0f3d2c4ea8f4c840f345407f8d1682c72cac0b185ad040d15862b08b2a8b0b3c842b88f1e8b070ea46aa4581954a2a6451444178176155220ac415082e2cea274c41f080d020604084e9023d15fe20784068afb18cc31b811c8af700f401a457996560484257883101de102a2bbc6910b4e15245e486648aeb1a4c34a8b3c809704842db8334807300e402580348ae72cac201840b0b5a29840b6457193562caa2b7cb2f027615b626083de8ad70c4c2aec425070915662ae840a85872ca415385588517209c21441899ef63e320b3ced51dd23bfa04cc1670132062206dc0db0585020604083cd051506966be81a51afd05be08f848f007e05ba2b4cf691ef5159e0dc81fa8a3b14742864565905210a20e9c1db03ba046a0e8c1d103a6046a2b1c8c117e2230a2b0ce39106e38ea2afc9c70b6e08b22aecbc10805156e7768f028ab3052412d44d589aa0f6a2abc051025d155620783fc88a73dfc7c7444988920dd413c845303720b040fd455388022e5c1fe44a189422cba2a8c39d17d60f52177c5c105dd153e2fe892e8a9b17cc1e843d993f2035450040a1906a0f64050840a8a93169c34886688a8b2cbc09d8b2f09820c32299c68f0c0a1a1a298c1d50a57147c28141878982061a287c50f165d14a659585ab14be0f62292c60707a112e626684b88a47268c2d585ff0fea198a28acb2f02920b7a287c1490a0b137c16f44f9894e12ba27bc4cb077113ce2a18b2689e302d405c811a89df29cc1ee424594e6137c45e424384862db412244ed83c6078422c44eb94e60f720b7c16f16ce05d2274c2dd07920e4a174c13105d1139e53984d511790ec6381813b0761138e2a1829e89c32b1429081cd0a0d13660ec81d708b1057e2d0815e848f2c9c1268103048d134e38086ff023913462508b250e060f7a09bc1370235132e04b868089931ffc40382be898f029c34280a3094d1316153827e814b22f446080e3014912fe37d86f9023912ee2d1815e863b0d5405a831c896f03c409583f2849f2c9c1278093048502be31c87e30d1e17e44cb8666815302a40578686896b2b5441a89fa896717ec347866689630484114883f118d12be50089ff10621b2c09044ad93a2274c08e44ab905610a20f3c1e7165510d64e88434891b02ec24644a982360cc407644a7947628f40904249830a0a9c20c4247964e091c5ad8248832f2c940cb8194886b20b421a44a187be2dec1ed42a5854a0ac459d449d892a123c040828a825f00f405c812f0069126e593829e8933078c0f0811a892f1ffc3ed8418892b06740d082388927041c1f9448f833a068408f448d854e0a34096827e863b025403c831c88bb18c41e8445986320c6c08d444793ae10fe421842884673c0c16a4159932a05643fb8232887b3b44775443b9da23b9221ccea91d7d0e5e73f8e9286f739fc74c437786f60dda1bfcdd91bdd0de66ec8df483d307a46e143739b5a370a1b6cdad1b91070e0e18d98816702cc6ba436b9ab235d20fec0b31add07ae6ac8d6e836305fc1cb8eaa82ff05fc1bc8e9482ff05fc0d881eb03fa39020bfc17f1d0106c61b581b1088e381a1b5c209087e37c2104c1f5087a376a0fac1e9087637120f4c1e9087236ba0f4c1c306fe366a0e1c16903ea36120b4c0b303d235c20a0c125002208240b440b3838605046ad4071824a02cc03d81dd00e10a6e37f89d3024e1b5c361829a854724242f981250efa181c15142e58ab20b920b3c16708b906260b38ce503120dcc67d41c382ce070c1b58ce68297052c1b6444988921162244cf851f25121e7c18f9289073d747b944819eba3dc223fcf1b040511f67798f0888f73bc478444799de63c1a239cef11e0d11be7638ede88db3a7c75a446b9d423ad2234cea11d6d119e0fc8e8a82f337ec0bc44659bfa05e2231cdcf1bc911866e88de68017002c6c8445f8016363a22ecce50385059e22e8167197d117665d8cd2837f3fac0df41fb9fd206fa0f7cfeb1fdd06e67f48fee82f705ec6bc41af82f635da005c17b001635ea0bec1af1ab905ee22e81b903f607bc0be817b1a4911760d78d6288b706bc6af41bf9fda06fa13ccfdf04f10db67e7836c88b33f341b6439f9f960e7a229cfc9073d052e7d2814a88933e8c0a543699f420da21bacf9f06d108167cd820484073cb410142019e560802165cf2905960dd479b42cb85963d121cbce9106f305fc73e41f99c9607e20fbce4703ed07b672181ec86ef38fc0f5417f83fa0ddc1bc8e3d02fe394a1bcc3791cc10dde1bb8e6e82f338340bc41c59c1607120dbce09036d))) (q (ReplayFast.packedGroup 6 0xc1421b44398c9210e2237c64908dd0b3632482cc8167164405941e98b221b140f441f58b221b140fa41fd8b2207f2104c5910d8a08220e1c5910d8a070a04cc59101310c06362830080171b140058da51b7509e6182827885830c1416046e38c923b0a370c6c51b411b7e3628d9c8dbb192476244b1907e12c45e288c2861f21245194231861e08c413246db8a162e2428143fb8cc6095431d83fa8db31884199866c8a671b5451e869a836318844e08533009505fe36286490b2205fc21c860b03611b461298dbc86f30de40db44718a4211c441a8a008d9f26ec2e2442d885a079223ac47108ea0e2a305c60b1d1d0c161828b268d9337341ca46c78cce2efc33540f381e6124a362cd93039e36522d4cb271b7e372c2d441cf839e2c9a162c34705891a9e35385008d3b2cac4d1869c8a3b150c28e46bf8676138a35dc5e71efd1ae651d8a00826f04fc09b46b786fe0dda038c095068201c22edca3b0bb50f061e08b5b0785038e07180ef0bc103ee2c885930059039607280fb0bc11ad60b680ff13f51ace32a83dc81eb03d407641698b2233842c981688b2b16442ca46579b66371c32b42d18a860b42358c5b31d351abe28d8441058a2e2428546ad811a021c41f84a70bc11aae2a1833f053d1aa608d80950771147622083530a391a9e5d685068d4b1dcc3ba811c8d432cac2d0886d132e100a34fcb2f0882151234ec5a1080513160a484c48d3728bc5fa8a3081fb03fc07e89f88d332ca41438b2903aa0582346cb290fc60eba343cb290eee0eba340c1b71bba37ca1ddc3b9173a0eea33dc167006d15860e3827a836f15840db43778ac20dda0e2c561038911962b0846482f315840bc417f8ac205fa0d8c561036104e631181388cf3188c4cb898c8cef144428b802e814b26ec05246718a2e106a337cb290dfe0d2a330c2870989197e18984df05c1197631087e30fb116ee2dd86468c372c94438861a8cb73a8c46f8ea48caf094c6ee465594c22caa329ca29180628aa17bcac50b9902c659780b116ee0bda328c25104962cea0c6c77d0319193e3bd877d0239193635181468ac3380414c8dfe82f715840bd864b1ae505ee0bd8d8a8c9735f46bf8d6b16fe35a2324cebb06ae3ae2323c62b02bd19161a3855489ab1b3441a805593ee300c4fc404180820a540ba405380a601541c840b1889a1352018c9fb17da27fa017c1a3033e2cea015c02f006200ac05842db965202ec146825d96520b6c12e41d196520a1c0e88274898b071c262439b9dfe3c041cd8ee1087516c6042821689ef2ca414480bb04e911462fd868f0cd1113e22784510c311326296841a88c311846df8dca898f264447a898c815b199405686628907132426344818a8613da101c203090507b61018480836f06dc0f641af835e362a2b0c17b1b19120e2d88482859716c47b741f985963bec78a41f783ee15840fc8e8c8c6307dc74445b383ee3a1a165c2cb0b65080678c82008c3302f430c461580ee18522fbc2890176052426245d5934618c2103cb291006081a2d2c0770b491676431859c8abf10942af44d18c421ffc349868485d30ba4597449789a22cba22ec4971651111e483844682831dd42fb845c801b00340a04525920614922ccc90d0ba90d562cc8b2483bb077405e8355063d15462a88b2a8c871dd430185ef08b910d647984348c7f1484545850686d7116c1b54637864e140a31ac283064918c62ff86268c5b169c2014627906a2b54497461d9e2e080230dc5bf0149186605f811a8c2f02ec06b4615894e1b2c4fd4613906a14a223fc47f090100b60b481c3060206946b4402b805600b410d41ab807606aa121ceff006f16cc78982ca8067090c5934031806200dc10d402f805e00cc10d46118cce2ef4334460f95a20f5a306c3871655182e7518b9b1d490c1e43683068a13140c5d285088c131704460460193761a0209cc9bb1326263209ac1350272046a2fec86916550c8605e8458849b093419045f1868e17b628f850c8bd723fc481811c86470cfc2a183228bd3273c2538a308bcf16c47b645e589be05da1c6c7e514b60f5a16ec2dd0719178e594864100d517761df8b93077900ee41b8b2a804705cc011803a871b0e4c5aa838c86072ca425f830280d701bc03585dd16510bee42582fb0bc328cc5ee8a2c8bbf1f8c2ff86628bbb1f8425f84128bb727ec5ec8a008bb3211c21445d7958e2ada2eac9d70ba1174e0788295042d174643584aa8b9f29c40d445cd939e2b8455b45cb939e2b841338ab68a4b18cc29245c983be084a2e3c571067610120ddc33b017610942bf41b39afa35fc0d981bb023d0cce3478332808b085c022821a8b8b170434242af812a0aba162c51b058916566708098897718d437d85bd09750e262e283888a5f02142ca852f0b8b2e741c545b9867e161e28f838a8b0b267c4d48b3c88932ca43178af7075d081e31083b482fb081c6b58b251aaa06940be8d731b0d10de21b844888ff161423f4205886e0812165c5850595116e103845a86ef15841bb41ed8ac207b20fbc56103ed119e2b08466835f081c0d74163840e05f2059c163040e02ca0bdc20702f505fe103856102c605fa0f4c20702c607a20fac20702c607d20d8c163040e15840d88ebe83fb058c10381fc8413058c10382091bdd070e10381630385) (q (ReplayFast.packedGroup 6 0x2ebc2528b2701f61d6426684db13aa14cc3a788030c4215840e6871f068e147c31e8425080903ee59781390c8e2cac3a78b27039a3e6422084a5175e27545928a730a860d4c27080fb099a136c1dc82c7084a18942028371134620d43a585f70baa18441d6833309c61a5435c875701c90dc628f863c81f735540b1817b001635a46b9845508ae338404c81eb0dbe36dc2308b250e9e200c1a9854309c23b84129831708823d847ba89d51e1620d474783870b8203ec22a845709e2191207dc0fb0c4236fc2d4837f038a07dc23680e91b5214c43188e9b1d6211bc16a847308fe121c3ad8de90c321d04135826109960dc43aa475b85aa338407d83731e161adc7428e970e161c6c7768f030c3a179c7bf8f8f06ea052c0dc81fb0dfa08147c68f7b1ed200dc1a184391cf20e5a3acc2ef16491d5e52d82ba8eab212c1de40e98c42268c2fb85ff0fc615dc2ef84b3024213e443d80e88e9f115c22a874e8ea707342f842ef93820bba3a8c5c1014d191e59383f68b7f16fc323474f9652186434c474d909624f41e1457b80ee15820c1c03d030615ea17cc63905f10b5e77f820084f72ca430c82d682732cbc13d8b2b10ca04c4593855106a6138c57b81388e97295c51b8a008aa32ca4153855081e303c407647498fbe199a16dcb2902760b6a398c9c7098d1c9e3188e9a8a9f257c2a74465965204ec2324721895a174408e427b84f62cac59388650d562bdc09c422395c2088c398463d881a0e0c20487268adf07b4390453184a60de438b83728a071ca439543118caa0c4221bc5fb12be24ba1fbc51f067e0a021cfc437042d09ee5978b29164a2cac34c863d017a02fc1fc83270ade26ec594813b132220d434c827b03aa02f405f83f7030a1694193850307be195429886eb140228f425383330bf60e7c1594531939e14c23a3c11d095a1b0c4fc45098a422b14284436786ce0dc41df45038a422b14281430f95c20c3a3a2c1b903f5112659487770fc611223a1c6190cc11c8610087208e8318640c74293867e0a4a39fc5a102391cf64d185a10bbd081e3f182068e7702640f547399d361cce75886e08e630d1c14947238a3e021410d47138d6e0dea386c35309c51b7673c82088da30cfc0a183be88bf117c38546c59b5236c41b687128c3f3bbc781420986f60e1c38541f59b5207d435b86d104110b1e21282c687e72ca414383f30e19171e4cb85c689ef219c30f86c488cb2ca40ea84f683ef11940fb417982f207da233c46508cd09e60bc846683df09e40f741b984f206e2237c6dd08dd1c6e36e8eda8dc31b7476c41af835e1b820bdc17b0dc107166fc81c48dbf362436f454b8a962c9a0f3c1e716551ba638d8b2886c70d8c59446d393a21ba221fc8ed087d11c653084708a3b073428e45bb8e0216ea32fcb2b0caa20d413e46158cbe2cba2fbc08b0c29112e0e385f681e7112c079464d933a193225dc8670975195e3918b2686ff195c593437786fe0dda34dca3d0da61a6a396c2c908220afa395c2c9094e17ec363460f934e183a330c12d0cc1082610483768e531fb43ef82be8e4f194410c47259bba0de2391cdbf0cad05ce10f84a702e604822dac27305ed158604385b48aa32ca414385608137026c08e427b96520a1c0ea827a866b0ccc2a883348e433dd47b0831708a51c7e299821f0ba90c06180836c86ff07a4129837e8e3b3dec7c78f8d0acf0dd410285668583179c7b48f7f1ef63e3c7c68375058105ce4208833083905c60b98b4f02e105f60be86de8dc73abc371471b8c420d8a1cfc0ab125d05fe5928d6b034a05fa160c14b040a09e41cf81ef058206fa38cc82f1196100a353c3530d4d196e2ba86c681d7196c1bb40e7907e039c51940e9907e1b9407580e9125d1c5e6668d5519c2164c016412b947620fc51940f3825603ca331c2cb1efd0a0e141827e8cb71c1c1bf40fb999a355407d46499d463a9432d8648813f027c33146118bfe1a4c3f886108abb35545928d6b034a157238ace970e151c4e59382531bb91c4619d81430785039e07780e68e1f37dc0e246a99b0e1b7a0c8c1910d511c3630c82748e173ab4371455d83d60c021ddc1d703b2046a1dcc3530ab9079e4d181e6866f02dc497421984322d9410d41ad860236ca024c3bb00920cdc1dc884b03591c1e18083728e0b0cec19ec23906791bf61cf82c08df70aec55b46f9894e28ba19ec3c3077e0bc419e41b79be606da303cccd19c2164c0f44453890e179c22983048767212c1dc41e78452079a1a1ced71dd20b5477f40f383c203ca118c34304610506303814086c7200c1b18be507651bde1cb8438848f0d1c3574043848e010a145c83b05151bd61538b2684270d4c10946f196521a9434646ed9ad21bb4592409f813e199a376c1fd0dd910fe416843e8307060c09446ef938a26cc15f456782960e7c2b343f383ae0fca17bc8ef05ed1bb618085830059163603b808b0d961632375c8330d711ba641688450851039e07386e48d17200c0d846118d8e2caa2dac3330b4a16d42a8cbcf0d150fce07883f28a570d1c29541e78aa2169c0f3416d8c2219a42d6816c896312c409046e796520a0c150827a8dcb230c5e288c68d8b16f40af464991ae04822b3c2790582159a2c8c3530ad510de14c8287082503ee36280fa805b1b142c8802c860b) (ReplayFast.packedGroup 6 0x13f40b58329081d0e7e04a8b2686530ff431c83fd080e2bdc3984275938e0ca413041af85321f8c13a4163835e35f40bd81631aaa2df46bf40c981920e7a17fc2ff0ae5128e226875a8387070c251444580ee1b62115c0730455097e260825e87eb274425543ef8c5a2caa1e9c6c1165d05360a68b2e87671464594435989c22ca21a4c7010b7d081e1038b28837f06fc59742d386b20b4a07ac44501e90c5618a8556866323ec284414191e2050217ccb290eee1f8c1e940a5814a2cba11fc185047d096e487854c83a31a4c3a4416d8cce0a640b640a586360c6419881d1014a2c9408384b708ad07461fc81d108b1074e2a38539005d074604a8348814b0fe42fe8b2f06320c6c59582f903a60ecc05285c113760ce40aa8127069211620aacaf70b761d820a8c2390781029617c8b2f06260c6c18c83f90bfa074c1618a710b8226ec2cb884502a20614052815503a102964dd80a5047615f4053415183a6096c0a8809506c90ece597831b05f22cac18983ef07ea17f42e48543064e02544dd82ef0766165a17cc3f505f2138a1a5c459012a0d2217cc9cf165617f417c890d09550be65948af705f2243c252834a85f32ca42fe8af71656265c17c44a5965617f425282728383070437d46738c9e15342f986730d8d1d8612c8678805300940148218808b3bb4385804487b72cbc16f8b7707b5033651e80cd14611af635e80308ebf273c56384f88dbb1b7459540459ec201122b7c1cf0a962a6c28040459dc208cc0b3856e8057147c0e6808507160e3c0228057005509be04b826e8ebb116432241878882061a264c4c30991032e3c287830d8d026e065809a815b2214114888301591d6e2a087528eb30ccc09086050d111d5e2bb812087ab2efc1ea41938a3e0d1c1c5417782ee2dcc0c945e38fc6199433385a70bf2129a041c083079a0e3a209cb2915ee1ddc2f184128eab1b3456389fe8e7b3e3c7bf85e70c3a1ce616a8f028d6b0a6439486b48e1b04c41ee46db8caa0f7a335c521158e1b6a217c42f0cd61994044857107151c0e59486210d191b1609d8703165116c6144851f03aa16c232bc9970aed0ef642588490779175e3bb85d6873f03fc062839e876304c41d88b2489a72b1c48085cc86972ca4269834a8aab2c9409884df0d8912a643284c685a7115416944a38b2a116c6b986a90cad097e32a825f16550ce604b833881e3268c21b40d5939e2cbc57b855501aa1c3441a8ac501e2298425189f9165e03fc5928319063612a2078cb2f164a04c418c831b01e20d4c22b84ff064e13c45938095086503c61d08a7309ba2c9c0788b2e89532c9c18e84a88e6b2cbc26b844d07411c7e03b8a3d019a163a2aac0d515ee2c941a9855506a60e142138b2f026202e405a83270b3e03c45934717965e04c426781e7897a0f7206ac9a3106a2b1455080d50c420cda06acaa1152a2a7c3868ac5164a2cbc0988af315da035431089a303ce298432f86eb0b4e1c5a0f3c59d165e04c40f389a3106a2cbc53984ef074217f418d8327024a18b438f41e7934604ac21c871681ab20d459782eb09ae11342fe83a114c227e450080d503cd1c7e395858f0e2e27ec46580c30d3a0472316c8d10c591c5e41a872b0b1e0484066c0cd13f50cde2fd83370ccd1c36597851d164d1b6604385a70db11bde4e0860512ad0dc673c83708957211425543e780fa0f9a362c1a1009e065a360c14907b910ae1838678874b10ac29e83a482ef06140bb414d8022004c22b814c8d072cac4d18a5f106a16ac13e464789e20ff2309c2711ad502860508b2a89ab2cac4d18613165510b656a8a5f09a9047e2a3842c80570934015811e81eb072407a463d8d122f4c3414611934616ac13e455994be1b044ec825e85ef1ddc17b42ff8ab22caa0bbc10f0e6a05da172c1a50d5107660ec843280ff0b9417f402b80fe00aa300c057049914ee29d8b3a8bb314ec216456195aa1d1a209c7e10d4a104a115c22b0bb1053626f814d0ac20b7a2eac7ff08310b067708343046600dc10082c08ac3051408d4531884a101a28cc7770fc20f4a284c9dd0b390f4e2098bd307a513863f1862f0825132e6ee81c4894b134c2df44438b661ce221cc5a70d2219921dcc62b0e790e5625389fa82df169c3324017802e005400c816e86ff3ac423742b38aea0aca1b8ce8f070e1bda0fdcb2b1346168413e41ef8ac204820dfc31908860f7a0dcc5c10c01060e0f781be82732bdc17c40fb8bfa0f7a074cb2f165604e407d8f9906e22c9c4d189d509ae137c41a8a730a860d4c27080e91dc221244e0843704c216dc253830f0e1903a626f83871d1e35540b1817b034a060c2ca836b0d5236dc22a84570e2e36cc6e6839500161184539883513aa1d3c26b8441164e0d4c2a184e101d21b140e281f708da1d0c6f481b70c623a6c758846f1b52094c7b083171eea3c2c6df83730d6e3a1474b870b0e363bb423e823308fe187424385e71efe3e3c1ba814b037207ec37e82051f1a3dec7b48037068610e473c839686e32c9c1fb42b7886e129a0c1c49f094a115c22a813109e2060c193831d164d03c60e680f10262154441a854306a61474284831d056e143422c89cf0a26146425083850e9611c432a89c7083e28e407e8325005e0024003804106be197a07dc13916562cbc5398b250c8e)))) (q (q (ReplayFast.packedGroup 6 0x233420840c3809600243108a99154a2a845fe80c9010e083c061858e819314b411483d713460ccc1d681210a9210e404489130fbe032401886ef0e59017e41a874b134617ec259845103a216b41d186b513661a8a020c9a30caa11c432f86eb0592140c2d388cd1366051c0904007965e14740988009063a142c22c85d3070a2cac3a583df0db60a0420f8427098611c407e85131472010402f800706bd033659286ff164a200c11d404b965e2ca40258127019a0c8434c40cd9652012c06681fb025a04f455283df165204b412f8b2b01fe268c32f85ad050e07540c58175030214520fdc1271652115430c8698819b012c5528b2f0d322ca409d8127017a02fc1908327019a2c9c11d81df030a062a066c0c504be0f7a025cb270b362a645528bfd11f62cbc025844d165204ec0ef815f07be0f8418c849107e5012e16d834d03f629c402585fd1656268c2d084510a3a0332025c34d03f629c4594813b097e115422b87410c320ae402544bf82be2ca409d83de819b2cac41a869d019a08a20fdcb2902761544592415f8caa2cac41a81fa827b2cac2ac813d0bfa135209ecaa511fa23ec0af84bf027a1c24597825f0e9e0f7a0afc59b11f616f41a6815f1655156659785590a3a2c9a1b8c37116551a8e46686a30821173e36b85ce8ddb099459e8a67118d05de5928185021e05da339ca7314e20e8459245d382d62caa0ebc0850a3e075c2e943c989fa0ff20b8c3530c8a13b403d404182d60d4c28e82810dda144c01781310082197c0b842dd87920b720f2c4dd03c90e6e21e839a878b00741e2459d8ce60472285c8351655099e31c8af7095108ae03a82670455126677081668743130409883a0816f3b3421e80b6887f2b1c4e7875f02422fb42fb40df93a210fc06f859c80270d4c285401186a6141a007c013001e004419384988dc7147c226850c872f1c2c371860b072d139615884e48deb1bfc32e4505965e04c428246ed8976156408e407b86321164278807b063d1af64d183ee883b20c420e83ce8b4b2cbc09884d6846b2c944e98355021e06a409882348a5b28f435e441b8a5a0a5c206841a899b2b143a542e3860a14c2025c5a50b82029c25382e302561b54025432f810a0cba25ac6c30969066e19f819a878b006417883c483cf13340f343a9964a35a41d482c080bf0c9459d83e100be05c236cc95f0ded154e2b885528bcb04c42f24329921e0ca2360c5770b2d176637683728a07140c394843889cb13942ec410382062c92344c7df0fda2cf2323c9a3106a12cc21c83d90241175e4e785d688d7103c323446988d211ac3058e9a83d716540f546858e322caa336c83114760de21c2c459070919a64258720858335cc35442a993aa11342f04257967628fc12b42019dc23b3476a8eef0e7207b40b382010bce122416042a185420aa459d45c993aa273c2e4413990ca04e224cc4990425199e6e58de08c830ccc065462d9d1e0e1c38a442388460f1c1e045a38d96168a308c32707ed054619d815080b3016412b460f8bfe19b2022cecd1dc22cac73c83871d063ac474b86e10089180e19985ee8bdb0c4c2ab448593aa29cc2428a3289172754087848b145913ce279823e8927024c593423f8d0a1a2404b823e833714fc2f64103820606740cd41998a3e0e3a0adc1070926056c0cc45978ebe1a3c2f74305964e165c1fb40e584ca2afc2d740e38b6e0c12002c84101ca038c00245ef8fc615ca077c0ef07a916fe39f86688257273c09544b7820e12da2ddc5331649165e597845508ae1862085c729057e12cc085860e86f328045ed89fc83d307a412983788b17195427c8b2a8afb1a442d3842e809b1094382401f809a007c08d45738bf21b1a2b2ca7307c1157628d833f0a8614322abc4250b8d14962f9852482db05b4595453b823a0ffc1a440818a3602021cecbed0739028e053868501460482209c90d121e2ca425f84128a7316542ae4401938e26ec20043c5867e08e41e245358c222caa1d2c2a909b60e920cdcb2503322d440cd45199402195438645099376219433c44e78caa29cc1f0447d8caa0c32227c5fd05d50fe653087348617133c26e8b3a860b234411642c786260b1a15ec3470cd502c65978313016109de1ff856480db01b459540d99daa3bbc23e847f090e1cf418240b785aa3bfa036c509165221c44da8901165e01b45788aeb13160fe42de813b109222f418988c91196234446788cd16522b8405b8849117a0c4c3ac80d905be0c2c2278a3d061d02de05b8b29057a0c2c51e8a350daa09dc37a8b24816f048437b8605016e1a2215ec8bd01b3137c2738b250daa036415e82ac87f314245948b2f024629c459281490a320fe405e859f064d14662848b2f164e2ca45388b2502920a9c13b406d920226d44cb887100de01b42be898c8a132bdc4808641132e162a270c54b0a7e194a1ebc9a315a2296c3f683d689af2cbc26b844d07c112ae3bb87e3049108ee59285c114e208ea004ca6d001112a64dd84a8894b17cc3634009938a00221eacb2b07aa102a219c84b10920f021e8c42703c90e7e29a853a81f303e40ce8170865317bc30183d082bf219c0af416b88ae13fc22a84fd09e205ac1cf845882d705ac4328328873f0e7c219432988ae11542788644815702dc055863c82d7115c22a84f109fe) (q (ReplayFast.packedGroup 6 0x22c047c08f087d05364cb82590271051e4318430803f240400f414590061712085c35b0215045e0038ab6821735a45928ce1199a164c0fe83fe81ff113437c40eb964e36fc12980ea81f30eec59440ed9b8e03961298680819336a408b4081810a161a03fce7916560dec104835701b101f63f184a480eb2cbc26f83da80e72cbc189814c80bf1f8c3074053823a17ac42385d08093130407c8080804f18ec1fe402596521ddc103401f932e042a000c01f1b7e2c9c1cd8f0b062e063c7478001004a009c310805309fe113422b84411eea3d8403a80731d9a012423181751656333477083870b2e164c0f482d51b5209dc12980c902f6017c0768053088201d41cd8b2708ae01cc23180270c42007c0248b2b0b2e33340f48da902f6017c01289dd108a10a45468a0104ee0324129817505aa164c1c38ee115522a847668f61089a3dd427e84ff1b7e3c2c18b818f1d1e000467080b305e236c46e3811503ee11b4166847308fe121c03e8a39001215c41f1840b119a1ca433085d501c901f603f845907da01f418f40ed81da18646708de901661c3c7cc82f103ee36c42368dc7059a1a04239872708fe1ccc2438eed1e0618742f38f7f1f1e0dd40a587450dfa08147c68f7b1ed200dc24c870b1d2e39e474140ed86960b3a03fc2d5070e3b847668f0b062e3a3c1e486191bd21a0439387331dda3c0c30e85e71efe3e3c7cc837502961d1437e82051f1a3dec7b4803709321c2c74b8e791d0501ce4ee884500e6001c0ff8b2a80eb01241cd8b2700a6115c23186550882113401380090c4200944ee8845088e10a40ba8b2b15422a3454c8aa914be1d2c52d822b07620b546aa8f9900ea33340f4827704760a0423085a9070e3b84766859300a611047b0844d1eea115c0138009003e36fc593839b1e160c5c0c788451d1e000422c8e7919c2119c12f846d1b8e0b34239807f09fe188459384ab043a043c245806f0b1d01fe6d482530e86045413a8de908a21ac40db86b702fe1ccc741837b072e080203ac6b309de12143728a39119a1a24056406f859217ba029cb2707ed01264318b2a804f2c9c0c78b2902921542012c82b1655007e593818f0802116c0768001068e01bc03a8b2b10c6051c415843111a20fbc1ea855f0ae204c427383f90a86171c15584f508820c6c00f8191004a009c0298389009201fc0d540ed94e6115c0a281e101da0f842738b2b01fe11dc0a3882b151a0152231c00109e205c222dc9dd108a01cc00381ff16551006200886316551006595884511a21b921cdc8450b322caa0c7c4010736063c22685f088030734593439b8a7e063e0c78b2707ed063e5928a71108a13fc27d84fd08ae2c9c2e0839b08b62cac13089c70802063c22c8095063e0dbc1df445b8002186459584519652002431085c114e22774422814704c22a8454c8aa91366178439483ae888f001c369439b964a0bbc59540b7873602da218c82b088d053e0a786c516490ffe670843107fd0d0e770834286930dfc1f38348876318840988b2510060ec21d4c23b075235521adcd6906b510e6399835707cf182c74b4341812a0d041f3428b860e0a2c08e44278a860d4c1df441183be0c8a1ffc1ad0b06097a1fac5ad165508ee11d86a90dbe192c0f543f38a422b1c28343bb8c421a1a1d1c8310bb5045e1808681036e094c08b43a199c2164c0fe42f18d52069200cc42500320bc40a8438d935e263c4c643858e0e06921b9c1a1033a01321b6c33f0a7e0eec371436b850216a21b1cb290e020d8a0afc541039a1b8a08cc5c102bd045e6de8706822b2c9c6df82531b8e132a089caf3022e045408981190576175a1afc0b5064d0d6e04c8d730dbe0ea46aa873a81cf09dc14084610b52039a059c09901650d5e75986e0869b3acc38d43499d6611ba194ceb10e350c863188468857318c474e42978b6611a20e2cddf038906de6ef81b682c7058c6db400b82c6002a0bdc17b1b690a060bd8db684ef05ec005402d805a0db213ac02d06e5097e0168db2847716541b541e98b2a116a0adc15b164901ee19d807a8387070c0f4422b81161c7a107c7730de907fe03a827680d701ac59441fb933e1a8a0f3c9df0b9d078e1d08b2e83770c4c0dd41d586262cba0e8c1e7165d07262f28b2483171af459541818c660ca20becad3071905e614b84c882eb01bc115416d8a86078c1ad850682d7072425b415f94e609d20a3c86307e904f64338348821721942c4406b8c5601aa061c2590a11012e6b5816302fa012c6f481790e1e14e406140e78e1e05e2064cb271b7e094c23140998132116a061cdb71b661b2202fcb271b7e094c333404b801636dc23040418a7a1942003c0410b36012c09e8a99154a2a8447a8bfd11fa23ec1ab8b2f02be030c098805f165605ac1ef84d9000e2c9a02fcb2f00be1474593405f965e169409880090c422cac1ff89a307ae168402f88350d7a1a1438f812081872c9438084f71655001e25b800680832c9c595835711f623f447a8bfd154a04f40258127154218840668a99000e2cbc28e81cd02620024296883513460f5c3a5804109ea1134061868f0bf6017c0e886550746280408586ef019101064d18b2f0a3a20d40e681310012150c31082810082135c18680fb0942159407383ef08b20ccc09080950bf600cc0ff816c8193) (ReplayFast.packedGroup 6 0x20c292804c8107164436084e280ff2cbc0e6832280fb032c0184077932e154a035c077011d014e0468602809b2cbc03582471656219400588bb009a137c02986b30d3619b40d840139b7e004c59340758b7a16dc0008ac7152a026c08e858f018a02a41ae4071854e0c1413f406b8eee2bdc269400b96562cbc0058777164e1ed40e785c3067e091c2a18213001e0fcc4ea84550cea16dc2de86a5105601ac03d812f09e20abc193406b8bde032c1ca404d914e013202fc313030d012e53084c101be012a02bc31300e901563f18aed158616ba00fc62f15ee007a026c99701220e74350404b906a1582022c99f057d00e6741805e802706b4076400b8026201c3ff8bd30cfe19f4593805700160cec59584e3165e04c419d87e315da00e418984df0ad6155c01a4039939e2b1c2db85bd154200042a6811d0d8600c404184a6806b1acc360400b964e002c182866080171cdc6b581a5164e164c6708013100e1ffc5e9867500ae061459785c30762090402a8d551b7e00d466681c3013235cc178836b0e7606b46e38607038a002c0b1846103ee0c8401c8ecd059a0c5c7ba8f611f323c2c6f483771d0a0ae40258737030a2c9c59785c3076209047ba8057062e3d840098f0b1ad606942c98ce1100e1ffc5e9867500aa35546df8035199a070c04c8d7305e20dac39d81ad1b8e181c0e2800b02c611840fb832100723b3416682d51bd20ddc742805f08f211fc24380451655012e7e3807e808b2b1c76683171f322cbc36e8ed51dde1ce430e85e71efe3e3c1ba814b03061bf41028f8d1ef63da401b8499016e2b842e6837112920c4c0e485050aae178c24540398fc617fc3638b2a806b36fc0d28ce10e6e35ac04c8d7305e2004c40387ff17a619d433f867d164e015c0c28b2f0b860ec412080551aaa1cec0d68dc7062e3dd47b0836b1f323c2c595804d1d9a0cec2b58e8f070e01146f48039009600d439b8185164e2cbc2e183b104823dd402b83171ec2004c78588070ffe2f4c33a867f0cfa338404c8d6b1ae60bc41b580551aaa1cec6df81a5035a371c0268ecd009637a4387803906420b3416a8b2b067615ac1c38e8f0e4e1ccc23c847f090e16f42078f99000239e47418e970e163b5477787390c3a179c7bf8f8f06ea052c0c186fd040a3e347bd8f69006e1264151811d024e08d40b88495018e066201ac70f06421c9c7e382cd0e66117c01a405f857210e2022c33b00890136595804d012217fc4d187e3088a0f5c28586ab15aa0cac19889cf022e133408e8747057612d4442864d094d0156597805f00d62cac02a406b86761f8c5958a5f056a1b1c03e85711352267c04482bf00d60c140ee85c904d61d54007845880d7297c366806b060612b4038408386ba03040fd82be80e320ac4fe40558676150c14f8a5f081e1b34563808500aa00ec0c9405f885a2caa02bcb27165e04c4011404d9346017a01ccde901c9008e59784410072008a022c417091a01c40ed8458807313b42ae40359d9a0362009cb2b10ca004c57b8b2706a6138a009c35300262cac317867f164e131c2714023965e11042b6401386762cac43287e30c5e008c2b8840f081a0fac20483e907ca00e45b9819f034606142e18045002618bc57b89010cfe2632009c39f0cea199459383f5006a004c59740458e6e35ac00581a50046103c66681e91ae61aa40b184610fc618bc2b88b2b1cf210341f5840907d20f9401c849516e6067c0d1819d03420b5476685c31dc2011457b849516e606740d0862f0fc6170c33a867f0cf201f43328b27121a02441fa815103a6047401a83bf024e024c04a8057091d01167e3839f077e0f0c02282f30926123a022c5930cea0ad467081fd0cca2c9c6df85a9092635540d683f5009a0254233848f0c1a181c0e18dc7006a3a3c23682ed038a046c16686b101e6003c2398f970089004e0f286770266004a02bc2ed023500e65978b2b0b86061439b813105ce06545398355021e008c2b8862f0fc60fa420783eb00722bdc0b68b2680731f8c3178571081e0fac1f485c3030a1cdc09882e7032a29cc1aa810f02de2c9c3f1862f0ae2103c04e8737030a170c098819514e60d5408782e7010613044e7840f0b86061439b805710ca04c40ca8a7306aa043c17385710c5e1f8c1d58105020e18bc00f83eb07d20f94425843302a20dbc01c81bf0236064411b831e820b0ab4514810502221ffc33a867f0cf21b943328a8304ca22142d740838cea16f43638ac7010505be593816d813a170c35786750b7a1994363808307ea148415e8035026705b4193409d813a05ba096c6cb0061008e593802315ee138a011c51f0fc618bc5958023092a0e3c0448675010a1b1a011c023165d020e2fc85f3094e12b42d18030804704b40118b2b0b560fd459380830252127c1fb412d965e147c3178b2b0e6e06142e18083032a12540bb8997071e0e4c01d8865041607cc10882ff1146226c44f84e1131a1b8c2c08506810704cc096835880af04c41424023965e2cac3f18023092a147c0c7838e80472cac0bf81330c5e1cdc0c287e30b860d54173819514e61374267818f0a3e020c0bc8b2b10ca043c4cb85b9071e00ec02b814304fa14a4201829114c2226c44f80230ca613844c681f11532141a0c7c089010a09520bfcb2706b20c14330417580ee))) (q (q (ReplayFast.packedGroup 6 0x1dfc3374083964a04040418b2b027a03340a64083964a07a46d4817b013603d42d48db10202030416a83171eea3c2c7668e8f165639e41c380e508ce11b47cc8ee1059a11cc06c8b25199a07a46d4817b013603d42d48db10202030416a8ecd1cf2119c7478b2b070e11b416680e51dc211cc19d8f0b1ad22c9c1298ce10b2607f46df81151b8e02cc03587250ab6009c30e8ed504063ba4121808308223d8206ccde90e1e01ac2ad861d0406121c5938dbf04a6371c34080271daa3ba412186631f1e159c28e80d881cb29c44e78533061e28ec34540c1964e128a059c7070b0609d2041cf99165e3da40af80c11eea02cc18b871c805b2c9c07280830b0600b2080c101165d02ce18b80b282032ca459381c701fe02f405f861081ff2ca4143816081cb039459340f583d20ea2079c9c7137606f2076c6330319038e28b850681bf050c20a839081b33e347b0856881ab06941604045834a011204ec4730ab611fc04e40d19dfe07e2065c2cb091103061658f808167179c24440af9dde3c12051ceed08f5026e13b84608123275407f40178a8e005a046c0af1651022626d811e803b18a412d4019803a0062040c803041d012e0e58340805b012c016407b8986106a03ac77d0301015e0a784ea809708ec12f400d801a2cba022c0b30d51009e5958e79008900360018057004e11044ea800d0a162b5418984df02622cac35989f90d8605042c883070119003600180270282015c593844d00162124098800d165602ac277804b02460c74193403791a201d2013c05708aa115c1a38037009a009a01bc0570881009e0448b2b0006024442480ab14e6015c09886b3081e275422a8457068e009c2358037074e01ec1bc803b010102460018057164e0224006c9c1165621240558a6d165617f411688cd01c60c6418d89d508ae13b419384f1001a025c31e84d101361a3c03a407b938228f4048848280af015c0988b2b00062124065800313822cac2fe884905de03045638131164e022431084ed0156091411681e309ce1594465858d014606140ad807a8197167c05582e9001503060608056804f18e401340c1964e02240988b2b00062124055859f09da084a057caf3100e1062055c9c104c102864e088c481372b3c56986ec812304041a886050c79022e0f3853a8007000c18280030cc22c9a03ac4a7025a08a2024c305058d005e15883d08007188402489cf1656005c0018b270d9a2b1c0048b2f00ea022c5938003002e012419d840f010a2cbc23a80910136029424b844080eb00c451b8a3900ea1ddc57b8159082621940654091881e0cec18e80f50a5e116416c846a8117005c5958a5f106a14d200bc01700062cbc5938075863a0fdc22a845709e21d7200bcb2b00921ddc57b863908ba00dc00b80091376219403a80e300922b1c044822d119a232c46782650462120c21f82bb0156055a03ac33f0006103c18a8091165d005e0248b2f00062cac03a84c102620cfc28d82dd081e005c24e8b4f025101d631c8af7095101ae73c8b2b1d1e0e1c2214049964e1aaa022ce830c59005e0988017009100de57780a08007000c597813105d6000c597831906360db201ac2bf06f1000e00580af01163c2c6668de9165639e40608f61139e2b1c310805300d619240228af31f3200d411480d5006e16ac52f83a30eaa01d43608333146e28e400187690b0900de16a8ecd1d1e0c5c7ba81e91dc235540d2823b06d6039c387846d0d620b3439984731dda11fc78184870c3a179c7bf8f8f06ea052c3a286fd040a3e347bd8f69006e059c3168e8302d2004a022c621015e03044e78e7916561ddc0458f0b0fc637a422e87030832201c06c80d114be1d5402a80450d8103460f48d6b1ae60b94073836b0e1e0a5c59387770a8618843f18249165e04c418b8f611eea3b846aa81a503d6004c74182b90692031c23f848701a218b406281670c3a00dc2f38f691efe3dec7c78f8d06d2052c3a286fd1f32081206ac05300d608a431087e30bfe268c29185df013e1b0406a887b14e212c206cc621158e273c3bb89a3106a0f5c08b83ad099a0bf2068c33b084a1554081833c81832cbc593851c806b2cbc09884df062617b401a408b9656022a057c6ab164d022e0458865165e04c43178657015e26ec5938089045a232c0608023087d03063558b268117022c2248b270d55022e59781310c5e2cac59385430aaa017c32b80af067e024c3558af7018210fc081839880a718840458052818b3b8406240cb871a117459e40c58466031477640c79dc211cc16a40c586520f9c1a6409381260f342ee40c18c4212aa056c8c3146628a406880ac816f0b7c35982e113aa19b2054c343006d02864ca817c813b18747e3845281372bdc1d940998a6e1432048c31300ae0d7c298408f94c2135a046cad5106a0f644c888eb0142153c2bc408980162cbc09882eb06360c641b6407f82ba0a2a03aca5f0b2d002e310800b164d013620784f1062614c2005c33f0a86002c3bb849a8017002c4ea83f6801707342a1833f07e616dc5e28b2f009a1f8c595807f0262002c35583f708aa115c3a18419076a2a545508075024a190c22c858b087e13bc095408386020392026cb2b165e01fc0988543067e170c45388b309be0c4c2f685bd0b82065c1b982df0d6627541ea882b0d4a) (ReplayFast.packedGroup 6 0x642048421080e02f405f83270425006659d83250065004e5978347164e013c1898013074a04ec18281d10a860b8c07180508027005401688031656014c59786210fc60b145938347044a0c5c7b08f751f320c4c7668e7903d237a4374870306c6053c37987750d4a3554256882b04760dac073870f052e0b34009882b095a211c00c857b094e0aa41bc854b15c62b6c52d8a5707e615d403e401987b619ac23e856f02361ab432089f880273b8400c80030bda0b5410984250a8600bc6b4857707e6024c53081eb094e17dc01881b300ae04843c280131076098c01c809110f6221404e872f08521074785897d0672109a028c4090095013e28885370a0d012e1508283167501161898347036a045c021c13b074a0c4c1a38043064a12e459d8033881a0a3c338402d80662cbc59284df164e0c4c1a38015165600b403980450292040c28786b313aa115413d86190cda014c03b8577087d0116592802d09be0c4c59482f90fc6014c3bb8105029e0f6c22e808d0d66275427a805502ea19b43af83330b4e15dc217899f007600d2021c511013100ce59782c5164e0d1c59284df06260054595802d00e600cc1d281490a1e0f4c35989d508aa09ec30c805300e201dc2bb84f907e614dc080863480672c945978b27005a0b141a384df062600545958b2900a604c435982df13aa00be2f685430aee0fcc27c402d8c4a188416140298ebe17a453986b2804f0c4c09d85450db61d7a00fc62100160cd200dc219071e18041c54015802a2cbc226819a802b005459386aa802b007c09280151656099c78583871d1e39e466681e91b52026c0bd80d91aaa08ec2d4846708da36c408a86b106fe36fc6e38b2704a62cbc0418131034a3e6418b8f750a3a3d840b483850e4a3a0c013801b158a001c4e78b2b106a188442489c115c21b64014822b021e08a40b986910b6e13ca00dc0c7018a11fc30e84870d763e3c2b3801b1ed202a41b880eb1bd20a1c26280bd017e1842014c9cf1656268c41a8ae10db206a42c78a730b4e062c32f85fd07b9007e00f851f05a22c9a00fc015158a273c5978313165620d409286210a3e0d1c00f8b2b024a00544d180070271007e00f813109be017c35986b901fa191c14c821707061094202401f965e0c4c1a381b500f6147c0038029164a200c5978313158a001c4e789a3106a18841118437000a00b4220857b056e04840188a010a661b540698a61003d00b61fb8b2680531094202868307060df410c82d301d20f6c27d8b2706ce09441258095044e04dc04481d11675007e02b81a6802b147c1a38b27053a00a46b5801f1e163b3400a8b2f0216115422b8b2701061d0c6f481e91b5205ec06a85a90e1e01ac6d88b2b070e3a3c04d8e7904f211b416681a508823d847cc80f50192009c76a802d06e210f4057861d05aa0c5c7ba86bb1f1e11e4121847f0196047a016c0f51b5203aa014c01f1e163b3400a8b2f0216115422b8b27024a020c3a18de9199a07a46d4817b01aa16a4387806b1b622cac1c38e8f013639e413c846d059a11047b085931f320c5c7ba80e504e23b846aa82d5014605a42ad8ce108fe00b430e8487004e010a00fcecd002a2cbc085845508ae2c9c09280830e8637a466681e91b5205ec06a85a90e1e01ac6d88b2b070e3a3c04d8e7904f211b416681a508823d842c98f99062e3dd400f80b302323b846b58d5505aa028c0f5855b019207b401384871daa3ba416b86bb1f1e159c00d8f6901a210ec1b88ce103e9005659383470a3e0a7408584fb165e0c4c593825308823d8422a845700f60d1c28f8ecd024a164c7cc83171eea39e45958ccd03d236a404d817b05aa109467080450d92119c6df81151b8e0a5c16680c10262137c27287430e2e37a43408e83007211e4014804b002a007c4e081b5080a194410c803306de025c1db826d065a065c0178059091d012e77083730ab6065c0f682710166121c6aa8f0b020e04a2014c51f009e0144308804b012a00a41e2824c81833b3473c81e91b52026c0bd8b2f024a18840858b27165601143648467022a0a5c1668dbf1b8e0b5412984411ec227547cc83171eea2c9406788030e4a3a0c01c8479019a17040608f0b009211fc6f484870d6e1b7476a861f0c3a1aec7c7856700363da433d8ee10446001407f833482531874021c67b0085042e1fb8b26808b164c6708ccd1b6201140854125965e1d3c1fb8b26823f159c7b4801a823729cc26f85ba822f115422b8619022d010e35d8f691f1e159c00dcf75062e062200ac015164e006c1278b6d0085041e59382531b7e36a413a8713020d005e26e8016823312ec3108af70612053208bc313059d03560f4823b01aa184c6aa4111936e240421541078c1a1c2a082cb2f02621852081cb2f09be110428a409b82f6026a080c4210812101a067cccd019d03d666683a08107020c5938543039a0a4a067cce10b261762041cb2516560bbc04180f516562c9c597851d106a150c1a98ac513462c9409e80070c42000406689cf0202047409285f5069e033c3088549125e025c18d813f094e0f3c5008427077a046435941018efe1e04198853a81ff29c44e7853281eb2cbc5948b27038e03fc05e80bf0c210366595883514be14d2041c0830d562c9a041c083165d03064dd886502a902ce09e8af7029a)) (q (ReplayFast.packedGroup 6 0x30c59540118676000c0078085081e0044593800d17020a54042823901ee085428f4011871e147a007c2671655002e59381cd014a002c006807b0006103c0428717052a00441a387230a3e0a7c0078041007a02e406b805d0afd002e001800d052a0cbc20780850e2e26d41a387230a3e00ac125838f0c72002c05a80b90c21002e01f81a100f6103c0428295026215fc06b805b0042002c18582a50329004621a8af700da16d2007c00d052a004431b8327001d004603c8361016a076410d822f0a0d00165978003000a2c942258b26800b000c05d8347000a075c009857f138e1914042840f0b621194310813b00220a240dc800b012e185c1b2803d02ca0c9c1ef4013868e004422c81d90b8203cc1374011830a200c11e400d800600140068b28801f05ac1104009964a1c0430d4005965e06ec5938b2f0276008c0048b2f164e077c14680bb027609fc0c28b2b06a6150c2e483f3000a2c941a985c114e202ec31080f3014e00dc30485fd10ca105a005c69702890026593815301760a2412e400793761d42002cb2f08962c9a001c003164e0732001c003165e14745934003965600540018005165600541a380030d96001c4ea8a3d006218fc2a18b26800b05d42954003965e000c28e8b268007005400c87e3000e2cac001801115e62a7c54a8aed028e18840028009165e2c9c1a3815e8013022c42485f300121782002c00700322cbc593800300222a2c54f80050c422c945958015003204c4005805313821504086808f089e003c34885b7047d001600c800700222a5454f8b2b002a000c5978621016200140588347062618845768a9f15e62a2c3f1813109be009416f84f5003e014c01487ff0242267c15f857d00760072002cb25000a014c40181ee80232c9c595801500322cbc0018347044a009c016800b90921f8c17789c100262c94098800b0142098400885fd13aa167a016c621003100a60298756804f006459580150006001c5978621164e014c1898347044a150c10985ed0c7e27542bb802f0242129c0848a5717da0074592800515c625544a88adb0565009609884df016d007626f851880072cbc00a80190fc6001c5958003164a0074012829b14e2009c54a8621000204ac29d85f306661b1a013c353164e138a012cb27165e128a00ecb2b002a00640018b2506a62c9c59780070626109431080b1004e2bdc5508a9f152a0124012880300062c94380814f053617b43f180530aee00bc00e8121094e11f439782a905f620ec2ce8480804f2c9c1a984e2803b014c2bb802880332c9c5948b2f003202fc05e861080331a64597400f965612bc090883101dd002616486c6800f003c00a8b2b000e2cbc0ba8323164d001e00e800f002a00640038b2b001214fc59783530dc500265978001053614ec3f186210be61b1c4e78ac7165e03e409d8a710eee014c1998009164e1a443498695106204ac011875f0e962a6452d81c0803b005400c800f000e2cac5928003165e00740058849004e05d422086730155009e0078007165e007400a8019164a000c57088490c42002c09887e31656273c01384410982078c33980fb048a158c056830f137e08a402a806e804f2cac00a800700322c94001800f165e04c400e800b0c42273c008c8490fc6014c4e08013015608b453985fd002202dc090401d964e2cbc22685410ea5006659385430ea61d3c5974013919608a419985728023021c0d886210aee1ffc40389a910f2267c43a8034801f1afc5934007802a004c007800705ee0054595800f164e001c0018b2f00662c92007c00f164e150c353400f9656004c41a801515aa003c00387e3134617fc0088621013e006400a80130bfe2cac4d180070fc6188404f817d077223c4476820d01c21a9425a8419100e1caa00cc627043e17dc4ea852a80232cbc1898b2b002620d400a8ad5001e001c1dc87e3164e268c2ff80030a8610941a98213164a141c1fd862113aa0a6c2d3868d0bee1dd40088b2b00062c941dc86f111e610141c04011866e0e04090807f0809003e0098b270a860d4c00881d505c60e02003cb290d3e0064009800f002a2cac4d180070bfe189c4ad8acb106a03c45948b2f027610fc2d3857704c618940d740198026003c593801516562ca434f8425165e001c4d185ff067e189c1e783c1139e2ca42a185dd012a0bd409a80970e9a20d43738313008a07440768019081214c405f8619064e049c18683110e41003e5938013003a2ca45978543014a00441a98213001e115430c83810a610076593854316520d4c2808b2f058e003c22a861880272c9c5978b2b002a00b4009803316520e9418983470d3e04ec37381d1139e00e44cb86230cae0074151804b09a5007621285430032018c20484230da213a442582f5012a02fc2cc8619064e049c01385f900ea1a3c2df40198a861094594813b0dce2b1c1d28043003213d422b845500c20f2c30c87110da209a44258097012a089c2cc832704ae048c018864f0d86007408e404b8ef6044201ccb2902761b9c212804480670c4c1a387e30c42014c40180810eee1a1c1d8865d074a0c1438080770d3e07442bb875f004e296c52b8ac709f6172c212804905c60964204840d0bae044c0258ad700ca196c38885f30cd1004e5938b2f06260d1c027801316520e9409d86e703a2) (ReplayFast.packedGroup 3 0xb2f164e000c1a38001063a0fdc308845508ae0c6c23540018002000c16d8b268003000459386aa800300344dd800b164a200c31c80070d9e000c0028af714e2000400482730cb20eba006c003001a115422b8353009900361fb8b268017002c3558b2680170cec0018085081e003c00585270039002e001800d007e0684005833b15ee2c9c0078295010a01ec00b80a50026006400884cf002a0c2a008c13107b90036007833b0006103c0068b27010a004400d851e803b0f2c1c7401983420a5425e8325002b0a9432880da8027103c0338069083e0f1c06e80df0782035c1f8803b008e13c41a281270d42)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000800000400000a00000000408000008a010000020200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000800000400000a00000000408000008a010000020200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000800000400000a00000000408000008a010000020200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 76, 85, 87, 91, 115, 122, 157, 159, 182, 207, 229, 231, 234] 0x4a00000800000400000a00000000408000008a010000020200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
