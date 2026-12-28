import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1706d929e)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1742a845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x107131) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x104a07) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1b432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722d452835)) (.fork (leaf 0xc21742d84d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15787e)) (leaf 0x1e22c457891)) (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023846c8d1)) (.fork (leaf 0x13623c45883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5588b) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1538f6)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae17c2b853) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x20220430841) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10815d) (leaf 0x11b806))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e234466851)) (.fork (leaf 0x1e61d439863) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22e454889) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e62d459893)) (.fork (leaf 0x102159) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d81b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee65ca)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc598a7)) (.fork (leaf 0xfa1742d81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10c16f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2b9)) (leaf 0x1e22c456831)) (.fork (leaf 0xf21642b819) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239462865)) (.fork (leaf 0x19a2444688b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1558fa)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15224444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5602c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e62ec59893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15e23c4580f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17a2744d895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1736df2a0)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1b432845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x18ff1862e)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3a472865)) (.fork (leaf 0x1962ac45883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3544a855)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11620c05803)) (.fork (leaf 0x1622b4558a5) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1548f8)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2581b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x120890))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1528f4)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xee1642b847) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f841) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233464851)) (.fork (leaf 0x1021c436831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x63e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xf21642a849) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca31452865)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43284d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(finish h)⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15687c)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1101df)) (.fork (leaf 0x1922a444809) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1722dc54839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6a054)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x16a2cc52835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3346584d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc558a7) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1508f0)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1aa1742a815) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1d436865) (leaf 0x122894))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea2d452895)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x19a3144684d)) (.fork (leaf 0xde19c2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18bf102ae)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842c851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13225c4a889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea35462895)) (.fork (leaf 0xfa1d42a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e6f52a6)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746689d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x124898))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1762dc59893)) (.fork (leaf 0xba16c2984b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2b45282d) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 58 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e75cc)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xb215c29847) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043f879) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b819) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15629c51883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x15222414809)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1857032aa)) (leaf 0x1622bc56831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61b435863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227c4e899) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1822e45b839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635c69853)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d459835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17a2844e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x151872)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xba16c2681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x2b5)) (leaf 0x1e22c456891)) (.fork (leaf 0xf21642b849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xfa1b435865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f62f45d83b)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x181efc2a8)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae15c23817) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e635469893)) (.fork (leaf 0xf21d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e62dc59833)) (.fork (leaf 0xbe16c2581b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3a473867)) (.fork (leaf 0x15e27c4788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1a432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17aeee2a4)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19426845))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c234466851)) (.fork (leaf 0xee1d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xde13c1780f)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1887092ac)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc4c839)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba35469855)) (.fork (leaf 0xf21d432835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xda1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744a88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x150870)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1d42e855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432825) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2744a81d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d452835)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1578fe)) (leaf 0x1622bc48831)) (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842e851) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16e27c4b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17def42a6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x124818))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10915d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc778df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe1742d81b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744680d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d236464889)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1541a815)) (.fork (leaf 0x1da2b45288d) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1776e72a2)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043f87d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x16e2cc53897)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bb)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744688b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16629451883) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1322240c809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x184f022aa)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1822e45b899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2644b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5702e)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d4598a5)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822f45689d)) (.fork (leaf 0xea19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x173ee02a0)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc59837)) (.fork (leaf 0xfa1742d84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce31c53867)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2b3)) (leaf 0x1822c456831)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e891) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102175) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12620c09803)) (.fork (leaf 0x1622b45582d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 55 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2444780f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d63346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17a2ec5683d)) (.fork (leaf 0x107163) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c4b857)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a6ed2a4)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xee1642b817) (leaf 0xba15426845))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043e879) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c234466891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1568fc)) (leaf 0x1622bc54831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023846f8dd)) (.fork (leaf 0x11e23445883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6d05a)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2b44e83d)) (.fork (leaf 0xea1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5582f) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x172ede2a0)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1aa15422815) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea2d452835)) (.fork (leaf 0xfa1742d855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18c7112ae)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642b849) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422644b889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1942a835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 55 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x154878)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1ae15c29817) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2444788b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31823) (leaf 0x120810))) (.fork (.fork (leaf 0x10613f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152874)) (leaf 0x15e29c4782f)) (.fork (leaf 0xee1642b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f861) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c436851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642a849) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16629c51883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x19222424809)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x185703604)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x19226444809) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xea1cc32835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6704e)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16a2cc52895)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xca18c22825) (leaf 0x121892))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43a859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215422815) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x176ee62a2)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc53837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x2b7)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10d1c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x10a175) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15587a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x13224444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e635469853)) (.fork (leaf 0xf21d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e23c4580f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea1b432863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x153876)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438861) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x10615d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e62d4598a3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43284d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1822c457831)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023846f8d1)) (.fork (leaf 0x15623445883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d42a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c638a7)) (.fork (leaf 0x16224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10e1bd)) (.fork (leaf 0x1ca1b434865) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102a03) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc5388f) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x902180cbbb06b60c021c6c3a9075e09121c3d04920b10bc61788ea687070bc4752438185e23a8a1bfc2f11d410dde1788e9e84e309c46dd437384e236e21b7c2711b6d0d361388db4869709c46d94295852a36b21a4c2951b550d1e14a8da8868b0a546d34343852a3692150c2a11b1d0d061508d8c867f0a846c5433d8542362219bc2a11b0d0cae0058d7e864b0b74696431d85ba34aa18dc2dd1a510c6616e8d26861b0a7468542cb859633ea184c2cb19f10b361668cec85c70b34675428199ba0b8c1408cce860f0b8c665409b9752026a182c48f17750c0e5af86ad11110c06242847285ff0f6c12042fd976e15dc17dc33b07350be649d8a9d14bd0bd675c8ebb05e70cf45db42f19d36000474e42ef914e22a445588ad048e266c4cf8bc685db124c23b42eb83922eca0a0cbad0f1a0502169cbb300ba2eda162cd031a0a0266357809917710a866c1825d1b090a566d08da30f1909fe6c88bfd1b2509ce6de8dbf02ea2eca138cdaf04c236c2084cd711ade2fd46a340fd81fa356a005c00b1ad6356c137800b05ae0b746b581091a3a34b469f800b05ba0a746b581091ada354c6aa8d471a7634ac1758d1a84df34c45f98d328213356c6898be71a29002e176810905ba34bc16b8d2105a634441658d0104e609c413f8295054209bc005905720aa3242005c00b193d09be1378cac85430a8465b4295852a331213fc27f19a909c61388ce484e70b14679410985ba0b5c14e82cb059a350c6a28d331a5a347468f8d151a1a33ec67682ef050209cc6668ccf199232f40848cba85df337438f8cd885db0b7416b829d1aae35646a382e91a7e34b468f82eb9a16340c5f08d0485d3351c6988bed1a650b8e1718cb9049232ea171c27319790b76691825f1a490b5e14e82d31a1d0a7616b82dd053a0a041398cdf19c233646668ccf199232f40838cba85bb0b3467742d7859633f2169c2d3059a0b1467842d3859633fa166cce7000633a2165ccf504b633da162c271053a338a138c27f04e2334a13fc29504fe330a14ac2a1052a32d2150c2a1058a41548298c8e858b002c64e42a184de32aa14ec27105023342138c27f04e2330213fc29504fe32ca14ac295053a414c8288c8c853b002c64d429584de32a2140c27104e632fa138c27f04e232c213fc27f050241448278c8a8503002c64c427f84de329a139c271195e09cc13f904d2096321a13fc00b192909ce1378ca284e309c4139904f209a3222139c00b192d09c6652826f975a3282005cba9192500260048c43001509b60048c41001509ae0048c3f001509a60048c3d0015098e0048c370015001e0048c19001500160028bd7000d09860028bd5000d097e0028bd3000d000e0028bd1000d00060008bcf000509760008bcd0005096e0008bcb000509260008bc90005091e5d78bab178509165d68ba91781090e5d58baf177d09065d48bad177908ce5d1800a84632e74005422f970e002a110cb850015087658c800a842f2c54005420b9482002a103ca3f0015080651e800a83ff28ec00541fd92c6001a0fdc961000d07e64af800683eb257400341f192b6001a0f7c959000d07b64ab800683d3254c00341e792a2001a0f2c9290005078e493800283c3249400141d59246000a0e3c91f000507163d0800683831e6c00341bf8f2a001a0dec793000d06de3c78006836b1d5400141b18ea2000a0d7c74f000506b636b800683531b54003418b8da6001a0c3c6d1000d060e367800683031b34003417f8d96001a0bec6c9000d05de363800682d71b1400341698d2a000a0b1c69300050556347800282a71a2c00141518d0e001a0a7c685000d0536341800682971a0400341498cfa001a0a3c67b000d04f633c8006826719dc003412b8cea001a091c649000504563238002821f1914001410d8c86000a085c63f0005042631e8002820f18ec0014105800e18e40024103800e18dc00240ff800e18d400240fb800e18cc00240f9800e18c400240f7800e18bc00240f5800618b400040f3800618ac00040f1800618a400040ef8006189c00040d98006189400040d58006188c00040d18012187c00540cd8012187400540c98012185c00540c78012185400540c58012184c00540c38c1e0022060c607001102fe3028008817b17d400440bb8b32002205cc597001102de2628008816b130c00440b386960012058c347000902be1a28004814f0d0c00240a186820012048c33f00090236184800081170c1c0004085860a0002041c3010001020617f800080ff0be4000407d85de002203dc151000901e60a7800480ef0534002407582960012039c149000901c60a3800480df042c000406d82120002035c107000101a6064800480cf031c0024065818a0012031c0c300090186060800480b302fc0024055817a0012029c0bb0009014605c8004809b02dc0024049810a0002022c083000100fe03f8000807701f4000403980ee001201bc075000900d60398004806301c4002402f80de0012016c06d000900ae0358004805301a40024027805e0002012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x974088440b88162ee2206c40d177110462088bb8898f098c263440f881e2ee22cdc2610f45021e12d80868067092401941cf839e2eca1a7c005069d09a6134859a8397072c5d9464984ba1d6a17bc00705ed0e761ce8bb6874b09b45cf439b874a2eda19fc39b176d0c6e0048ba6859b096c34c426f80121842069c33f01a635e46b7873d1ae1034e324831b1ab609bc18d8d5b0c92034c1668d4d1a6a0c6430782c506120b8c3108307198e2f64664426f9a8e352c13782cc81a734c40698d3286d30d841b4824081c72dd443385d681c3038c07082408cdb238c356870c89f3197c27c409b8132026a334c4d50481199600486108cbb284c50d8bc68c9b2b7463f8ad68c43188466d431b8636358a30ac6152039192e30a901a8c930c6c6b242c5858a341a307c60f1a2d191e5818adc8c8b2ee449f8a2b1399190e073820f079d190649f89d48c7f3fe45868ffa8c7b3c2c1d88f0c879f096c1e781c88c7739144578e468c733d745038f5e8c6f391445a8e468c6b3a044898e7e8c67394c7228e47182d02ae36180ab113111c65dd847117d611ea318c3e90b5118be07282b283a307445d9462d96ae2d445e3462b878611da314c477184e11c2313ca0313fe2f1a312cbbb08fe129c23d462382ce0ae415744b38d82105a22dc57f02ba151221ec9690cae26221d0c7b10f6e090a195c2250446090218ec4b109660c36360872885d3059c15442dd8292053c4c342d788b6281c5dc42a187422eda14ec7c50f8e090a14ac2490c9509fe3c088a9113909c6220843d178903f678583c11e19002e13f862304e20a541658d9f05420c74186800b053a0b5c16e8d7f1ade360469882e901fa34cc6b886ed1a0903f66858d1f01fa34cc6b887151a2903f66968d1b1a5635046a980fd1acd0c361868d3b065604246a7431d8656042418e8d531ad2002c6c0462384e6372213fcddd1bb6188c13f8dcc8c470b2c6cd834906e60d061398dc685970d04311831b1ad20b2c18e8d548c4735f418d8d631ab635ec6b88bf71add0c6e1658d511a9e0ba4166c2811a6d0b2e140830d1a790a0618d86230c4a0b2c1668621050118961628d088c47183c68c4621976e2ecc66c805f19ad187e74680071d1d187676380051d91186e5db8ed517760d9c76b46199f1a12e47c746179fde2bd47f84615a0322d7480b4613a07209b481d4325a0820024821431d861a3504192860f05ae3472186c31d0c260b1418646138c1e346a098c13103ae0742147ce45051e391a307cd130d8634520e6cd6f1ae21d343a382468097198c5d4804a8393023c04340739766072403981cc8c1b2d6c42c8b468c130ccc1b0830a8c0700041ac86028c0f07ec123460597162bc456c4603862a0c2a29dc6a71111123e24784850a761c32300caed15b517fe36e86530c9517f64d686a30d3117ee36d86dd048517e65758ada8bef2ee42f98c8313a517d652f8c7b14c117ce4e58bb88bdf029412245db9eba3d7c2948a1d1771175e5a08c83168d0bfe1eb82fe8ba72dcc5a045cf885e029c21a45cd8e5a05dc2e5c737048d17265ac8b4888eb2eec0728474860b1234182870e8b872f8c11e45bd82ba167608f81d70331166613b811f047d165e2df827b0475165627384e50481164e2a58555178916465db84b90749163e4cc89a3048d16365dc89d118f6274a0bbc72d02ee1ca22c3c9cd1771160e13c82448b031d243a58bc68afb2a7c54d8a99153a091c3a18745178d15be7e78aa11fa115b650c8a1f048d15a6575896715b112f62f284bc8acf2ecc5db850f0afe13041cd81c90142154e03982448a9b259c56c45479802073a2a1caa3154e2f1a29ec497168114ee3548bb88a6f259c4c4439f873e2eda298cdf91c1d14be722827d1c8d13f639c873b09f907964ea8bb883ab07540f289888a5b1d943ad4523932a148a295cb73151d117e8018269200905fe0bf845e8a533d742228f5e8a471cec522449391ce124a290cb4518ea2d2228fcbbb08ea30bc238451d9e5e3d12289cf9904c63e6a281d0230a0514465dd83d908e1143e5db857f073d14364da84828a0f1a6c12344bb897640b2281c4bb2055130e2618bb88a032a6c54c8bc6897312e45db44fd96e22dac5e344fb8556304415344f991ce1b7c38544f79766146c28a81ce89eb1aa45dc85b91286102a279cb750f022a32276c7b5172e2b72275c4a9176d13a636d8698898b1dac123447388e62eea0a2c58f0289130e2068c1f081d13065d9857f07ed12fe7e7852d1fa112f610485a88977409c1359028894721c44378242892f26cc24b44a18e52315c39541ad835a091a24dc86b10d2090a24ccc3108e5115e22b8bba892f26c412141d383a62eca24ac8a318e6226a249c8fb09230844154448388e22eea232c70918ae1c1a230c4751775117e0fe824688af28a45188bb908a30f0c23c444d927e2d6452d43d387a62ee2224c1e50485111e4338b75113110b65db83a318460e7a1d1c3a3176d109e2588bb685630b64158442590ce105a20fc93313110d5e1ab83510481106e5d9813b0af20baa20bcb771131100e12e87630f621d6a1fcc443087e09121fbc1cd17650fae26585a8876728041d943e987c60f9412043d383e227441d9ca05048d0e9e49e8a9d14b90e661f083df048107c65dc89cd03e227421c8c3cf0796) (ReplayFast.packedGroup 6 0x26323e9c6a105991f465dd80dd091211da3e4ca5b0382298a156c2a7180e0ab2328c65105291f0e0e281bf11411f063998c530e591efe57587bd927e052e4c4814b13211eee32d87370e1d1ee657582588f671cd435b872e8f5f154422d47ad977224fc5b485868f57197c57f89888f531af416647a78ad615123d2ca290cbe1e8e35688f50e111e863c68a8c8f3f053c0a5870a891f1cd4353870c84b31d8c3be425384a6096417540db891a1cd424740d781ae036c120479d8f0222823cdcae515bd1e660ca8bfb03350c7e5dc831f087e10423cbc65505291e562be87630cb21a02056c6c3015a1ca23c9c2d105651e4632b82948f1f133c26682408f1704643c4c1370ce11e1608c81570ce11e0e5b4893f14b914b63d7852c8eff1aa439a870c8efb298c530893b0eda091a3bbca6103ea296a3bac9350cf51dce3da88dc8ee31ad445587699146319c44f4763953a2a7c123475b83b61d66021867c8a8f2ecc2a383f68cd31ed45768ae082b7134c334403d807a036c0ad80328eaf0ce41854755824206623a9cbb90b72023c2044751862e0c2a3a7c1d703b60fe23a6c1350ce11d2e27184e104811d262b181250323064460281928e8f075c0ed82448e8b13643a1c5b50b511d065ac8b428dcf1b9c166473f86d60db4120472583c22a32391cf691ed614a47a88f331e791c867d88fc48e3f3ec47e0437f9f4e3e141bf471b9ec23dca362cf391ea51a6679c8f4c8d2f3c44793469585ea3bea349cee71df5187e7738f008c37187c30d46919c96397a347ce4b1cc91a362918e348d17387c71a46899c3e38ea1a5c34b1c1d09ce1398dea8d0f37446f5463584e6379230ecdd11bc9185e1bb86991ec50dde1a286971e9d0d161a286951e750d1618486931e510c2618486351e250c2617a861d1df90bd617a8309068a0ddc75842f585ea3ba2184c61506121a4473b46158c261a3c73046138be21a3472645f18a461a2c71b45238a461a24710452386961a1c708434b86860d2c6fd434384e60d0c6f34273866e09cc6e94263944a098c29144e993661a8412d88610d7a13a2193c5f1064d050e2f88142813b17c404e428185021b12171c2811abe0b8c30b8d76866f0a0419b86131ac1117e22f86148d3b1a7430a46af88be1aba38bc69d0d5d1c567e68fde8e273f2c7ef47059f9a3f72381cfcb1fb91c067d68fbc8dfb3eb47dd46fb9efa0e0a379cf5b1edd1bc67ac8f6e8ddf3d6c7b646ed9eb23db2374cf2f1e8d1b6e7988f448db33c1c78e46d79e123c7a36ac36f1de50bc673582f08da739b417846d19c86395a367ce411cad1b367218e588d97385c71546c99c3238b2005c00b1c0d1b1e0058e048d8b357c19b42818d8a0a0469c46c59a6a3532192d03106490dce8178324869340c481a4341a05e40d2069c0d31bdd0c1e0698dec8017034c0058df085970c1c6ea40d38d8a0d041b9834901a60b2c6ce46c5860e3762358c3071bad0c9681983248977409425d4615a02a1852357d0130c29192e808864a8d3f403c325445f9fda117a34ecfeb08bd18867f486208c333f9c310460f9fc6183a1c1cf8b07050e067c483808a273e1c28986191f25144e2898f9e8d333d2c34bcf370d2b3c94349cf0f0c6b3be430ec2f51dc90dbe75b836e869b3ad41a643479d660d1a30dceaf06890bd61bb861b0c3a3ab417a8ebc8c3b1874765461b8c363b62178ce7d05e10cf673d833c863339e418c461f9cea0c221bbc69106ee187c73986351d05187e30f8e908d233974347ce490d1b38cc345ce1d0d133834343cdf70697378c1a1c2731b9d0cde6ba82e284e7185c139834b068636546b9833684e709cc6e046179aba184e69a8d48858b33241624387998e0b12192c387064a184c81f4325864a411a1c3c3870c2e184c81e4617864a411222fc45f2002185c7fb445f88be402a310c6211ffe185c7fa462188be4022307c60f1ffa185c7f9460f88be401a1c1c3830c323e5a1c1c5131f450e061c086191f290e062898fa086ff0dfc30c8f9086ff144c7ce436f86de0dfc17a8ec486ff1874769436f8c363b821a6c34d06de0bd4761436f8c3a3b421a6c61b1dbd0d1e1a3834d05ea3b021a6c61d1d9d0d1e30d8edc868b0d141a382f51d7d0d1e30e8ecc868b186c76d42f185e20d1431a8e8a868b187c74c433d87060cf431a8e88867b187c74b431987020c6431a8e868633187c74a430986fe0c2431a8e848613187c7494307860e0dbc0698d99068d0c1e1398dc485c70b8c1a68345067a365a171c2731b850b1618c860f058a0c2417183070c41109e4b58427090513d604c84f4822309740b7813502211a1615c8125047909b61368b8b173d182600086088bff0974267811b022117f612d85fc8b87096c36d85fc8b3309dc08f85c30b31160612485fe8a5b0974296457d95322a6c2c0857c8d0709740b681370221184612d84e88af72b9c5818ada87930ccc5db42e592260b920e4c435184a10da06fc0df04b602a41e4820f039100262bd8009095e1842340c70b189e1c4233fc2a918120ab233ec19517f2065a065c25f0195001e003891c881310245dc467b800224aa135c26b1711182e136860a88f711ec5dd447988f22eea23bc477177519e612f86d88cef273c5dc413f8f1a2eb409f430b80020c2a33ac9d1177119ce00186888ce3))) (q (q (ReplayFast.packedGroup 6 0x391c31b88bf178d0c4e189835110a118ce72a86331c5e38e250bc7631525284e5db82a118420e7a508c333078a1d42507cb730b91206e41b881b048d07de08c819c83e707cc0fb8bc4941b257c7db4a0b865e10e2503c57f05d523964728afb074927f63d0867093f71aa412347898b961cc20b7c16f0f1127e643389e596ee2d2a4edc6a3126e090a219c435184210ca4eac1990062154a4e9c909113113065db8bb300ae15fc1cf8039098127465ac89ca939f238c3568708939b000c12249cb94ba317c53149c590ce2dd45a549c3943e1d8c4e0c003089e09124ddc94b0cf526d65ad8b4a935f2a84134499b877a2f124ccc1f303ee09c24c1caeb118902e605b80b91789236e46d824293030b7c175497f96e62d2a0cbc127032d25f65b9849716950f465dd848907a21f920fcc991029607e24bdc93f15d626443df81f983f2091a4bccb75168125de5148a3117720f0c23d45cb8e6a172a4b8c19300ee06524b6c72d18a21cc24b5c23700f208ea02fc05f176d2596370870c91470494020c04102ca064a420c5b710811fd613082468cef28945178bc68caf2ee445186768c7f18fc32b8fa51e363cb478a87f48fdf18fc3f7469d8c7e1a7237dc6570df50dfe7d2865706fd183e31f860e8a27195c28946b1870e1ac230dc80d0c350bd61c3880d058a0bd47804347901a0d1a309c387058a184c732434d901a0d3236ac80d0da90c1e1c3830685970e1c1654273858a0e1c13940d3870e034a1a2c2c5101a0e1c1a28f4c8d2b0b141c3880d0d291a361c382c50d1917c61c382c50be10dde162880d070e0dda184c2c5070e20341848f268c6b0b141c386348c2b0e1c162861492c70b141c386131cbd0d2e1c382c506950d0e1c382c506850cde1c382c5066d04261c382c50211148e1c382c50a4638ea365c00b0d951b2600586c88e2f18fc38b445f8c7e117a357c63f0d5d188631f86208c3318fc30c47019f4a1c0237ecfa50df90e0632b83808707195c7bf838292c33e947d4495f9f4a3eaa4aeca2f074904e609c867092b70ce42174031832600c40cc417182da05c412049599772090c4a989330b0d05ee0bc817b0481255e5718ae9178d255625484828ceb19dc63b867492a726ac4d6824292a32dd44a7cb591689130e5dc83c307f2130a4a6ce45051a391a4a0cb970cfd0d661ac835d048124be4338b77168118ae5dd84890c5524ae15d867e8c5318a45dd49299ae21cf46b749279a621b8469942e397723cd429482e2924b1d8c53046c78d8e090a491c2d1055d248649e8246923f0b141c3834b1bc10eb61d583ad17890cc61c683310735193e333864f052924765d982d10276074241dc5c71075246e77b8bb71e323c6c48cc63d1dfe245e7718eea88a32eec2448450922b3c5478b863d1dc61a4a155c4bb0d3e140c155490f913631bc44c428192122194140490b95e61fe2483c8ab0d6a227224cc0dd057619fa230c49908c1241625483c3085d23fe5758ade8d8f2d6449b8a5a80170e1c363800b1bbe20ba005c30700150e1e6c881271b250b161628663070d195e7c18a311f010aae81b8324819f033c16c82aa83df195c21e81ef131523f60b388fb8aee15123fdcbbb01ba1fea477ca1f0be505a60b481630e5123ae0b9817515b11d560eb875491d3129423e48e196ea2d2a0f6c1ed1525236e49a8a5a91b30cec2548438829b090c3c38402827b04f40a6872a8ff71fec5dd41338e5e04cc39448c5848e1df449d81fb1321230e5bb8b4491832ddc2f68438916f1cdc32d87bb116b313438547dd8d6a1f72458c7390e762f1a457c7350d6a1cca451cc4f03c9223604c86ad0985222e39a86b50e5d221e2bc8544910b263c4c8866315ea064a441c6bb0c2121f647a865f08c921ee0b9887985b213ea43bc73911e21c42136caef04d921d618b885090db262c0f7898890a30cd4185484f808200ca0f6c1ed151916ae2e885ab0b5121365dd836308e312a4238484b96b22ee2424c78d039d1fd67958f431eaa1fd2423cb751009201e4038990908b1b044524843876e0912420c5e30b5120fe12e8242907b3f647ed84bf1f7e3f0a41dc097103d20e67e18fd4906f391445c8e468b831704305483591de2222171cf3d1ea23d92140c6bb11310426140810905c520ce1ae8359101d20c67758efe860723d4181482f9be6077c6fa482d9eba11547af482b9f663f0a414c8bd048d209e5938ad8904b12a4408848290470d041b948219c36388a40fc125046d20762db85a88ebb0e843ae481b9c8a22f4723456d9eba15b47af4819913e06f444c481795e62b620c3c1e5030e161a40ac93f15d61f22409c9330cf520461b2835f0481203e106820f04810aae15f81590555203675489431d551d763ae864890172ddc36084b3037a227a3fac6f30e461bec7bc86fd07021fd2404c6c3085d20064538800900f31244c7480591521e72401c649048507ae0f58268900322b45e347ff9eaa3da23fec2d902e60a9a01ec05b00791fee24484728ff30e8456c47f58e063eac3f787f39f6e1fc67e38fd885af0b5c12247ef8e2e186425d869f0682140c1b947ed9156091a3f5c2db17891fa61b2835f06551f965dd8477185211ca3efce231c711f76455889e8d7322ac35c889e8fb3000412147d78cb6262c3cf814f189a1c3a3eac93b132e) (ReplayFast.packedGroup 6 0xbcc050874704be28dc3b18b5d152a2b1c58947258e4a3f84076849b0dba0aec2d38c730f2e2b4c2e483c317711c96433805f05723f842a0853501da023424d824904260aa4024824100d6066426f8b1f0dba188c48987950a7e14e4087872517660bcc5a742d38d8208042be8501146625b214ac781112219aa100c9030e721cca0ffc2d305d5017e076884b1fc203b4046849b0492017c024824109be056c576806f10d60e843ca82bb0b4e219c639853f0a72150458d85c917162b445638b910ca61b845dd829501ca193c337892105e61cd410089d1152a1a040ff8b2c90972ee41e18bba85770f745dd405f9fc214fc02f8bbb07ba2c7202fcbb31fc214e429f849b10ce1e542a0821305520aec329886b07421b7442582950cde0bcc02f82fd059203b42d38c7316ca2e2c5638b910a3e2a545988bb896cb172428f8bb8966315f4340484b9fc21e5407685a70a7e2b44589851f10952af649e86568f2b03b46188bba8b0303bc2c0466f8cde0cfa392cfe10e4a1e5456687968f6f19bc1cf47259fc22b2c08787948403222c39a891312da19bc17540ed9fc215044338213177607bc63988690a7e14d429c80ed040203945b086e10f6e2edc50984a907360bcc539847b157a2b2c59887248f6f2eec3db84a9176d1ede4338bbb1fc2150410981ef01da08040728b610dc21edc31182b90a7e14d429c8bb714260e6c1998aa900d606640d28bb2966322443ca4abd81de0efc5b28bb892f7122c5e2479598e613cc5468a9511261e523dbc49b1fc231cc435853f0a720e843298bb7142612a4337839b052a0bcc56584f3151a2a5444988910f2b2a74335c5cb0e6508067f08bbb0a7e2edc254848283df0aec06e82a881db03b424d896710ce2eec7f080ed0936084c29f85350a8207bc5b28bb7095211ea0f7c86717761edc0748fe101ce056c2ca86e101da07bc24d8001042631cc434853f0a6a14e42a08bb912a62d6449b83bf0b9224c432b82f317162af45c88bb714c612a454f857d08f60cfc51885870d52091c4bd866b06f625b45988201165a1e525b6c48508f52dae04c870e96cb000451884850dfa24d45758b310cc62622596c8f30a011ede5dd8fe10a7e120c2548bb68dfb24d43d543bf92a629120f7cbbb1fc214fc07284ad090503b636e896917663f844338bbb042614d45b28fe117761954124853f0a721edc579829500be2edc254848308f60cfc4bb80e7016a0df4199832f048210f40f7898b00de250c1e083bf127e281c5dc82db059e121c37e8271012a03b4596824496cb16f431182db059e2bac32a8fe10a7e2edc2548b6508f625dc49f837d13112d965dc84a90c4a11ec4bb837d090e26244c58943076e0f041df8b2f0df9274635487350e1d24865ac8763124a27443b5892096c3137426f8aa896a33f543104b4f834a0cfa59ac23d17c608fa598c2b90552064c0358aa8965f02541224b2d84c2172a43dc0e510f503b62078b2d013203b43874b2d9772102c2e286fc8b030e842c045bd857216f2591ce450512391a207cbb9081e2f8c2084b218b8a182a58fc2a917de0aba58ec4eb09052c6e1098fe10a822c6c15d82a8963703745dd47f996b22c4a368caed0ff11b3636886cd1c8a391c71e8c171c5d2c665ad8a5a83031c2c0c08708962f08441594b158022005c17f8333095210ba589cb4318e62d22588c11d0d05257e6ad892702111c0678589a11e191bf65dc8271178a16fc20546fb8df61c021c1c3830e010d1e1c186fc86330c641a34307860e3802069c0d31c051c064af870086df257c7dc434d869a20341b78ef4961f0d347784ae7869a3bba1c0cf7b07012aa60738aa88b17162c5d945678982159a551c0f9154524c64a3893090eb0da4120815b14210f2e1af83cb10e92ae65148ae69503269c540481392ce204a3c5c1570f1519d65ac8b4286c30d8455c43c589a60f1418b860882df137c0b746038cea2ee219cc4cd07ae0ce4301432392862ea419146878d621a1a586c3c311b12c2e280857d11e21c32583caf310d9157e49f8aeb131115662af855917892c1626e84df04812c0642e8b4295f703a42394af980b60cfa573c6ad15cd2bc632d898e95cf24fc5b489d695cb08d40924ac5934e2dcc4a74abf8492090a55cc4dd10a12ace7bc83808067016c01942bd857a0ad45e24ab195e6197c4c44aaf96b22d22556c9a716be2aae42c88c2955303a41204aa5977612bc23d4aa38ec61db452e4a898ece1922542ca9d12922a3a540cb5f13cb21644f2414d829a090a53fc4d709b209023a1c7430e8a135c1204a7981ce021a0a6c0f101b221540a64a77927e1eaa523c6fb0df929065208a47178929d61a1834b0a6220bc6ef4a7380be2eca537c04d00a608ea4b0cf650a2725847ba851294a3018c034823a80cb0164032823a949f1c34622870e9493242446e43a596ca0e92523cf0b077e3c32498c9310cf5291649b867a9487051c1234a419e1a3c2c1dd8bb6877f0efc5db471b8e360dfa4b7c96f1e19281e5d98173140d28fe0cd8bdb033128f642b86bf0fa528ee0b0816504810d9e1b38bb6947302cc1224a37846e018411e4a279c5e18ec71c8e4e8fe7039c39f458392be1fca098c131176509de13b858294430f3450ec5b90b51286e3b58a5a917f037449546378d7e21ac20b43519c8a)) (q (ReplayFast.packedGroup 6 0x3082644c93d0b9523be50083d285cf1aa447742e5926e195a0a1ce450512391a09fc07505ca04fc0a182e6990f314c399487395d624fc3dd8a5b04b221cc2474c7d823219c2634c2ff0905255615d895498bb21645ba8b4492b328a44ac49fd8002252c4fe8aa8986b293c3878c278cc6064a5efc9a71296204a5dacc6904852e6615b82cf055d215e42b8882858b1c6c1628b938a523cca411c4bb0a06208a304c3990c1129d67df8fc317691a7e34f850294a7294c549492798ba2eea406c6ad0f4a31ac0c94475977612b423a4617848a1d1c021819c8b072e4c61a8582870f30d45ef437f984e249c53a42c59726249c6138b9906fe203416283870c2e3dca31fcb93186a18fa48fcc27124e247a3f7cc350fdd1a5e5c9869685eb309c4938b9905e9184e4938c270c251ba65c986e88a3b2e4c28e4273924e09ca1a2cb93124e309c5cc83448d2b249c61386948d1b249c613868c8be3249c61385f086ef2e4c613892717320dda31ac9270c6918564938c270c29258e4938c2712c50d2e4938c270695042649381088a63309c2984523984e249c29146cb984e1b2a005cc270016385c71644bb986a12ea281cc350a0531ee5c98f2a98ef309c70a4c75984e384a639cb931e5931c65dd897b178a129423d40898146022453c4c6f853a2b82635ca290cc61c223d6ca290f5931a63c38a8c98cb12c407284828fdb22a43f64c63823619c262fc0e10905317625685108613309c5c989271dee0c22155cc350d5e0aaa017c035005e131a62cc52f1c5d315606e8bba94bb049c52e4c4f9ca2386c3454097812e2efa625c3c71741312657687b515b131161fc8bb8812f2d6404b8bb898871d9c58c4c41984e249c31a8531105d30fe1428bc4987b076c5d946518cce1942347c68f063130ee57a8ad88a0b2d6c58044b595d62b62033cb5d0a0a24fc531403780ce00dc51c412d896a09ba089c12d022619c261bc125178130d680f8b7f20411b266138e150d9118ce71f863298632e5c5a34c2f8e1a311c388414f85ba053c63f898e85130a34144824482bf057c5d94c2d82361d32613ce090426382a612ca0d1f8d308e1fc840a98432a745314c1f8d22186a60ec6990e3509de13b8245012a08fa60dca9d13952fa621b8be9087130662db823c982f2edc2bf8363067d3056518847a8687249c6ad892906850cde4938336977b389471c8bbc981f2b9c7814c0d977228a435685f29813259c4b48242980f026411b4c0195d6298a19bc929066d11f655484a908f91e4e0b9879297ff0aa41098b771689276e5dc865713b616324bac97312ea1c225fec7c50c912fee5488c7d15252fde093812514b5286615c821105d125ee240897a8feb113c50c87f497eb0c647278e6297e701ec1224bf184222c7a5f7c42f185a10c25f6c2e30a252fae10182ae97cf1024031841086332e6418c461b9732186a19ecb9906791b4e5cc86d285e32e64178469597321a52184cb9906112f965a688b08feb1fd41224be182b6153c2a24bdf9f7e0dbc7e387150fde2f6e2b78fd897b30b4415345b18b62182a5bdcb7b0eee0714123403f807e01242174bd780ea09125eaca7305d5015621c8055085d17b62f085ed168d11f624283c308f92f4e15c879297a328a432f87088db72d7c4d38b448b073bac7828bcf0dae3cb436d8f410dda3d545238f690e062acc2c187ee979f3c1448d4bcd824a0ae4407808f046d2f2e36f88e311b92f2631c8f489043394c319863b10412f0e2db85e107b208442d44bc18b8e08da5dfcb5d16b608da5dec52f1c9d16ce2d9860a976b15bc7ea4bb19e163c3407e884292ff2d644bf43d387a62ee25d7c65304852eb600282468a4f15dc2934abd859227ee48982ae87a727ec1e94a019772280455e427584f609d45e24bab8f1a19225d4cf0b0b1e3c325d3cbb70b0a017419f4ba58f0e1922470c85911c114ce2c5853315b92e8e2c28bb697430aec5a04b9f96ba16d45a34b9d93a231143bf4b9b915a22725ccce71059239ba069c0d31bc237a25c9cf2305763c822c5c58b176d2e36372879697132edc197843901660e8a5c3c3b7176d2e165ae859f168d2e0e01580298052066a5c0c91309f62422196c32d06152dee52e8c7914c12db65d9815d05d52d960ee81d917892d3e2518b4a96631a8c1664b2d848a09dc04a806514a229bc065432b865629fc3384b2597760f0c2548892963b37343438dfd1bfe20bc6ef861c96372eec25888110a3d224e5dd835316d9224615c880f05511e4e10187929097242436f872e8f2b244c168889e8ee72e5c48486df0ee51c965cb829d121203b636f88dc80bf017c4b380ec8cc3144c0fbcf651ece18e47a4869881db219c10980ed1fc2150437082a9057103b64338213176603b445f8bba81db3f8429f872505e6017c29c80ed0f2a0cfc4258bb3038e3f8426a806b01da0aec2d38867042631cc29a85410c460ae40d281f703321984576889117162c945c88bbb1396296c1e1857d0fc21a045dc48918b922ee41e18bba90972edc3ca833f1096016c5d9484b85fe2eea3cacc3117751c963928bba852b224c14a472581da0aec02f8a4507862ee202fc0ed057602342d38867042621646398fe10a7e14d429c8541093609243ca805f05720aa4024824109be01ac0cc8bbb0e4a199c3db866f1766) (ReplayFast.packedGroup 6 0x27f4604864b15ea21b2318c2110572162c69b84b9176e15cc3188099103e33ca318cbb704220ae4514815919e604942db8a7f183206643388631017a15841f48bc51022189464646978d2a1a5c5918cf897d70ae45f54d378d822df4445872f02661d8c5fd8a950f0225242e54d3582b234b409281a719c134ce4898d2c9a6316642dc8b2c9a5f04341214d2d857208441574d2b8d6e19e2643c5cb190e173240fc5b7103d1fbe7df8faf0ade1fba499cc091266090a694c5310d112d565c58b551691208e30c860f1045140e30c8502963b2c7463a4c7b9e2e31ea693caeb0f8a30246854d2586a611c268ac3d909592bbe31d8e4e92bf345421c447997760f0c242847891ef2e2c57788f712b9192e2e585fb0e1d033e4af8337019e351a281c45f0c1e12ec32583490a060c92054c4b7015130b60ab8c2c98a32e5c4e24bf98ee2201412347758eea090a275c36709d51fa625487e90a212ae6628827e90e728a445b86ad10e62ae44898bf9055d32f61308bb090e728a445b86ad197a2da44398770957332f40d48ab89a471e640cd812714b51f663ec8aa89a4328ec154437f9a8e37346ad892906fd0aae289836f1f8e1c542b782aa997f0dbc7e344ad895a2eea42ac855197d327e64f87089a1f37345d98de1105e343a0b2c1651745347e77f83869a3b0d9c2388bb688a7336c2978e4e88973d747af844b08a62f1268dc3c304e210e268cc21109c6138465c40418ac601023acce67067907ce0f9875919290d6607482ff06b112365dd848d01ba07bc41984608feb2c8c41b89c089d713ac288445588aa1fd22d9c48b0b6530660928c1897472e8c5d94d17853a2b724adc5e104820e644ad4d1580aa28e601c8a389a2737f463a435981ce2aa41ac875687c316bc2d440a987c202a2348c6910c3504e608c813899732aa415443879e2a31ea0b2ccb902ca2e5c0714165976e32e41c3858b1776344c0af816502c20bfc238836715d62b6a689cbbb03de084c4a84d1196ea126c2eb4d0f8c3a14c265cccb90b16343c1b38d088433085410c82409a1f2edc686838680a7014c03484329a1b2eec1ec84708fe31d1c3f88b6499730e1c2c58cb906ce34340af8aeb15b534366588bba99732edc65c816502c20e642384cb999622eea238c47117750d9e1b38bba83e73d747af8c9508a6112c0f94387870e32e2054c0a9085d342e56d8c6d15bd342657588ff18da2b6a5fcc2c9185d160e7af8f330b0508e611c8bf90475341e57a85f49a0b04646704d038a623892680c333155133fe6ad89290a4533f63aa824499f714c43454cf5878617be1fc85ee8e033c2c7868701133a2f1a627cf5d1ebe20b43fa44ad895a0394314438785722ecc0ac838704060b4415749a387160e240ca49158c1e1b263258502870f2eec5d98f710b163f845db84a9070e05645db8bdd09520ae42c583d904220abc33f81a703761b8407480e719e6049453f867119e90e1e8068cf7070e084c4a84387824a2dd45148dcd0596034c3648c771a8e0cdc58e8c751c521b3472d82f11c5e38f44108e67067a0d340ac88791252356c1bf8e25189e398c18c8b0f1dee3c0c36b891b18e61ba441782b91e920abc33f81a70dc233840cd8de11dc6198c34889d10c3624543498c7b1e863d54379872315660e0c1c3851317261a5c7858f0d1346163c3c08a1699f325345d84cf7976e2f740ac82b90b1625441098c9d055e1b840d38cf299eb2aa44088cca99e728a40ac82b915d624fc5ac8c8b17ee2054670819b0b96198c38789d1130e2624351858f06ce259c4b483a305e62ed2678c5e5199133be1c58ee299db3bb477f47f5943e1fd2675cf1518f63cf2674cb151551339e78583b71e19339648a8c7a991b2d646464ce3927e3002670c2b902b228fa66fc143000a206a348ce2f1a8e356c668892912c61a4431d8e1a99bb3bfc31f4cdb9c4a313a451c2b91145313e7178a271c72313a66ccf5112c117be21c8435065e17ba66bcb5916953356731831899a714c47128e3899a3351c6ad89290d19333e5598703141a3f1c155cfd90c320aaa666c1db006a19f2665c33306152036471880c8b670b1c2d94cc994fe2072663caf515bd1fc62e880548c2b185430d47ef8e0628343f887ee8c5f0ae4108862e90f3039443c4cc58cb6262a661c2b917e111862308bba998324fc5ac818697273cfc7a881f717263d9265fc787151132e65cb8cb88ebf1d7c3bd8bfc997b2da43dc46098c12090265dcb5f11c132e65ac89c4996f24fc5758b6914b51a5634a83090d2e32d631e8ee299671a4c34b4933926626ea658c21103dd2c065af8b00995f2ecc2bf8bb6995b126c4414cab800a172a5dacb75176932a608e8670994f196439b86808ee7219c3b9492781ca249a3fec0e50ff9329616782b5055d328e2e58680994324fc2f946bf90ca1afa0bfc17f1131327e0a4870c993b084c43382b905512cc651884728d7f1afc598462f85b218ba64dc37b0cf932661d986a90b191eb635687ac992f28a449f89888dcf1a8c35e86e69047117c3258822992b20b4122844f9eba113c7af4c93842a31f24bfc9a712fd245677b8bb71dda3bfc48a431b946a0c6a648c25f0e8d2d467ec8fc316a20aaa4e0cf5d1ebe20b44e0856c991f1a8c4414c8d927e161a3b6c0f901fe1db44924c8b927a)))) (q (q (ReplayFast.packedGroup 6 0x30c4d38f4919063dc45dd900d1f7e048c5d981591cb620bc7178dcd0596034c00580cf10f21a1c6898e291c7a1b344108759069a32bc7f083e30572030c0918bb302b20f9c1098b39055e13340d343e78246030c4d68caf16ea17e45d2878714a50f8e7d7856f176e3bdc1f18bbb01ba17f21f1c37f177a33545878f030dae246c37483e31cb620bc6e680cf0d0e344c16580d31c5238f441087591776056443c837f177a3354587800b0d9a0d3477b8f030dae246c3748f710c7a18fc77f8eed1bc212321f1cee31aae28a440a85fd1dd61b8477f863f175225bc4e841a7834e35620d8cf190dd1048e5d981591776048c0d8857918060ae41088d19193633e41f1875716760d9c47f41b18246030c1f38caf15d626b459d844d11fe06c460443e79776048c06183e71766056415c8d2d042204940dd867f01d2039c1958a7f155235745db41239766048c2c28bb6891b351c6ad8cd112520d120d5caa91121048e6b589ab201a2ecc71781ab091a34440918caf11fd12362b78faf1f7e20bc6e682cb1bc237a468980d31c5238f4410800b0d9a396c3ac834d134e3d247b88ad3159e2aec7f080cf1a1e2ef466a8b0f09f6396c4178dcd059637a468980d31c5238f44108759161e2eec0ac88791ab615bc7d78fbf00161b341a68f491ee212346a38cd112520d147768bcf1e0a1b5c3748bb71dee18f466e44fb9dc6113449f81b112a6042c4c489bd136e160a0d5cb75057235ac4d58bb302b2186c09282b9176635ac15d8bbb02b22b3c55d84fb024a0ae45dd8bb302b21d246708041034e06ac1578833101e2edc254833308f60dec1d144fb976e28a449f89890216198c4a98799032609740d384f109f63574554461b8bae34441098123055e069c6b18cc71ab10d1660f863b0c350b161a282c49ad72ecc0618585176d030e65780c29ad3186c346863b183d359e0eb8a3e9acb042c4a94d638aa2356615c8d589ac324fc4c44993927e264a6afc2a30fd135761af8cca9ab304940cc4d5795d62b6a6aacbb104be2ea26a9c2b91a3117f65dd8aeb15b62edc1b3895487a717f41e94c73976e3bdc31e8d1e979b1aa45e645f9981217e24ebc0e906562aa232bc35f18e517f649c865686931a8c5ac893f1452161c1e1893f16b217f435186c317be0d244eb4d51952607b43e182469a9f3bfc6754d4d9036000c0a14349888a0722192c3490649352e69e87629a931b841648c2e83f3139c27281f89a8b08245104d438d1e18ea67cccaf19f107e65548a18830f061c0fc81e4924f249c5dd4af795ee2a645314d4185a22faa41bc1190221073641b81cc9a7f2c3c7814cbd997a2ea2304c5950c111b9e52d86e69a7b1aa450289d6897b16e41e384bc9a773bdc5db8eed195a3bfc771863d070d34e6361843685bb196c16e870e9a6b24dc4dd43738ec219221a0c34106e5349655489629a2b1a8c2c34cf981862e8a513ca2719a933de32a824299e728a432a89ce99e33c6463b492382b2248a66dc8630ec21de45fe4ccf90a62f2a38fc1591a5918be0ac862e897f3ed47e18fdb0c32117c1a483250d92183c7ea8fd7097e3ebc38f4cc19dc632b2330c6c50cc132e61e382710869114e70d8e230d12114a658cf571ed132b630f8c7b1dee1a4a30dce1b0be2307c62c861a8d7f1b8c35f4c3f9c8a391c1478c3e8273058409c4511977612a42884c9b8572324c65c4c7387c621425e6c247076619e2195c01700260caa275c4eb17751fa63f48bba962303cc06a8cac92ef00540068bcc877f03bc07a83be8ee7239c3b9485b92ee2eea3afc85b0ebd1b4e267820d16210d36369834c85e30bc41a646d58da61b5225dc2f10da90d2625d8348868312ec1a046e998e61ba2646cc731e8531de6398f40860f0c1c63b40d381a631da19ece69067931d66ff8c7498ff0824678447d86a611f25a7cb97169d274e4e98bba97ff34945dd4139840a04e25efcc8d17712f0e6608bb880cf2bd40334aa389962f0a2c0c0d50b01215e07f8aa2814b110c2f583c30952029419d843a8f5b13240ae8551110d16ce68a8bba8acb15942d945338d42215a0a7c7ad177105260a4814e899b2bd429943cb899a0f2a409c9ab102514b643187870a592e4e5c982e2977b2ef466d4b818f0e0592516c1270385274e1e684890fc9059636089d28187030c5cb8164908b2df43c388448dcf15f43b186a9185d059606181650b1634244b3864d053a2354373430b86520c2a1d2ca2d0749258e0ac8bd28c37258c30d4a5b91da237c28049fd948e3da4667461386f2326a18cc4a312fd0afe30983188187030c15f8bb302b205944fe8bbb01ba2d645ff49fd81862ecc0ac8cb11775070e575893f14b5030e5d9815901860b445f540c3976605640b280c317be070c37085fb1702327431841c382b20ae40e182af04262b12499c98f18fe261a439cb7d0f022fec0e2889c838705645dd88790b16244c0d38873038634da439cbdf145203e407d87bb190e1a8c3338933093618c63c384b2838705645dd82b916fa28a42c584b919ee1e6433189d113ee1d8c54a40c3977605945d981590572330c69682111226030c0d381c3059e06ec15480e701d21b8431881590572084415486e101d2039c3608d2d034e244c5be8a290b1621cc356890f147a34d4092879914fe1e1c3c081990cc6) (q (ReplayFast.packedGroup 6 0x28401c8bc5050e16fc11d4aa7954e22c2522cc87063a3054436498f97763f8448982d9176e0d8c18e847b112628c44368c868e332e345398a07176d08be2a38bbb1fc2094c4d889b31b422ecc4d38bb9190a0aec5468a8f176e2adc5818b0906c63194360872512122e3433488ed114a29cc117898f1af612e4449454797763f845d9825301b226c44d98da1134e2ee464282bb0a8e1c9c38c82bb134e2ee45dd8a45091203743f28bb6948b26c415d8c85134e2ee44d98da104a6151c39387811fc22ecc0fa8bb68e332a345db8ab706c61fec36085fb0caa1e5c5398669131e1c642548bb706c62ecc0b98c151b561c2c2b382c9038a0abc101889c931f2edc1b18bb302e622940e284a91b4a36ba334c91305a2105a0fac6550f1a2eec0b980d906c615fc2fd86510f2e29cc5ea8669148a07d40fd898f09523052522c5cb048e29146b98c150e1d1c9e5dd8fe1176605cc06c8a8f152a1e343c0858b156e2edc1b187fb0bf619543cb8bd5095230543db886d0c9635cc6d4454797763f84242835b08f612a45db42539776269c5dc82bb1fc22edc1b18253090a12a423d425397762edc2548c85136226cc6d084970f0e3f845da8ab7151e0aec5dd8bb706c631944d38bb91b4a36ac12e850d1b122aa45da8bb70f0e2a3c7f08363159a126c32481c10d822ecc0b98127158e162c2e58da71b461b047f08bb302e62edc1b1849b14e61c9c287833f082e028404282d10a8e094c2a284c100e606244918bcb04ed368e64389131212368a6d7cdab0acd36b65dd80dd07a136ae20981f51321159e5d9850f0ace097c6d4c2470b1e33126d3cbb70e620ccc539833e9b4b12a460a4da3949a34b45a34da19fc225a45658bb488132ee42dc83cd081100ae0e8802b05d5301633481cb980a072a6cfc09517cf110c2064a3997ce28e42084d9d85e60cfa6cdcbb709520bf26ccc0950471365e40088530ed1205e3da88169b2b2d742dc8b469b27080c15c85988b232edc25c859117ba0e8a6c8c6810e221c2c04c8a31081131966328bba8e9b080c0b6811d0e99363e49a89ba839b35a40e68c1e8aef2edc2bb8335067d2bbe5778452936b21744da4d8d80ae143a2a9c0390aa5265e3c68280932b1dbc58c490f839e1e342a38909121d140e5d9815d0afe35b221acfbf1f6a3f0c53a8fdb0a05104e0f481fb151d0bbe4cb899505dd0aae04a8a510825018e63b8f551ed21bb455983831e7a3d447b282aa809b018c026843493372ecc0ac899a94a71ac45d98de11bd2294a410ce231c7e20826c5c3670a3d362637084829b0f12a419d80549b0b0d9c25a4d83866e1ac46f48d131c4a148c57782be9b032bd422647f78cbe2bfc3fb4d7f95da2b626bec909101534f65148d3c9af722c44254d79845e22c26a1c5f11a8535de15f863b0d1d35d63c681d08d671acc1664c2b976e0e7461583a29ae7060c0b5879495cb238c2e3809505922b924bcc86712f135c61648125032511ce5dd80d709120f0c2394d6f87422b82495c20f125535b60ed80570a8d09b64768b5304d933762b085c098b30f345d045318c5a337215fc3370d6237a4689861d0a62114c70d85f1057e316434748fd8aae23f26b5c55111f9291625c84b10f6526866048a450485036e06d83631775265e400899705dd1c1e514865f0e0d036e06d8b9701c526764ce89a0836706cc1cf40db81b613443d748438782210a663c39f01420cfa57eca9f151d19a64898cc681b72eec5cb8afd16b22c4c47386df0cd20aec5ff8ca709522bb406d89209abb0f5c6ae4d3b95da1daa673c51d0dd92bf66868afd0cd22eec5ac8aed11ce329c25483d901b6131257ec6eb0a21036e36f88e701b611ea533cafd07491e7e3c68a8e8cd32bfc49f86691452197c4c388e70dbe06043cf892093372d940e843b99c8a391c1478143050a0ee44cd4669927e2e5c686847105762d646ab89cb16862d244388a670cd11dae3b58a9f0be90b861708c0c8fd70b3c3f5426b8a0209aa07ec3871a76339c07e8143183d286e49f8a1a94ef28a453b4d638f1a2fea262c76314c2322c2624ca391ce328a50dca1b0cbe1a0262dc6c316290936126825704791cae3988c5b0e5503b647380ec9aaf2bfc3b2844c9a2305cc2a24cf380ae0e7a4feceeb179e3c1463b86d71eaa1ba437989fc941f269c5074a1b8cbe28a45ac8aff1396286c4c381fb0b950cae51489bc822f045c094832a99bb09ac5e34cc78f1a0baa143c28b050e0912640c5950a89085610a878a94a720bc68949a193422f1a24fca5317750c9e193849e98df29cc4b64c67812202c41504c5f8bba2f12210c42308420cfa404c809180530362ee812c980729cc02e8728975b024405885909703155c22d430d92120c3256bc09101620e7255dc057075e284a529c4b118bd26f632f8af318122622334cc090cd126de5758c6e92df393c19e483391722eb414441c9853a1932028c05103910f9e54a8c671521069e5be8b80818732bc0d38cf90b160f9c06147578ef21d8440146e5919a232c56b463f935a1c9230dc65b0e6e1c2a2fec6e519e50f9e4d689ab053a0f9a2c1cf511dda353a27dc6c1113d069e2c580c3034e320c09141a78b16030c5cb87f88247219c5ba8c3081872ecc0618585176d030e09181a7018632bc1f3cb3b0c990f8e6408c0c834f) (ReplayFast.packedGroup 6 0x308a5c6cb5b0f35265657f899484d32eec1b18510814302841344b8185760f0c4a88bb8896f2edc25b833b174d057e0af858b11ed2dee3b78aed0eed0cc6198824496af244c360872896a72ee41e1891096a31e345034b298a2614a47b24b21836e297a58ccb77162f269c66b4b0185460a5c11d4afd8f1a04ec44c4ad582be1e643a78bb2959b28a432f8aff132520de16488370326049c2264ac185722c5a55dcd1f00c52ade5db832f099202cc553cbe9086e1b0c484844694cf03d40788127100526463508c2e82df05bc4c84a4b8ba2317a522c9531601282624b85d2910f057444341e983d2366a4d4c5f3145611ea4c7c5b704221a124aec10301ee03fc5e649258b4e21345db48858592238c1544307860e37cc06982cb1b9a302c6fa449d977228ac24e4349935a0d2231fc8670c7d21066a182be87a72ee451483d28e4b219c392434b900e2212104c20910810c061b18300865b03c4196410b8696360a07ec0fd176d035606a810a9223367c5dc48f98aa2360247bcd6d176522961b18d84906f239c6b8426d945e09b208bc00f022d20ce1aa8b808ff72aec5db4205840a20da25fc4bf08691ede4848cce8f372d1c6428b428f130d9c6ce403d86ca00f23bcc8f914cd1d7645e88328eaf2d5c47b465789c2195a35fc9a90d7d0b5e16b8f5c81df03bc07a8b730a791cfe5d9815912390e565d98397072a0cbc3a381ce8e4f31145f4471996061e6a386c70d059230d2359c3f917d100b61cd802d067d1a8e6c98b2c8cd31a6c359424d849a324a321c0990d4610221c0cb5b04b107de0fb83808b372d4c5f2459796062f1a2bcc33f05d602140378aa88aef1d8c52f4567810a13222a3c38d0991130628784c117ad143e0e8802b17e513265db83a317ba0e6a257caed0989129e2e584c884c72824519826288b3049c3b3823c877700d40cd432989a21eba0e2c15b0f5d02de2bf8363177202dc5dc85990b7e09ec2cb8b2d047a023c63384590232090420783291462262a05bc543095e0d8c5dc8b650a86129c28780b707760712257c555164107160e2840e876f0d8c5d984af182e30541798afd0acd0ca61db8329054107d67d781f4836b06d46974543890e11fc5b242d79ebe20b416b44f38e6e1cc2264c9ed13e21cc20facfb303e90ff62e582470d6e1cc2180cb6111f50a4642e8b5b168d08be0b98b61110d07d67df856f16a107a61b18bb683cf090c60485fb0caa21b42e5870a83bf015c1fb405f93e6017a0e2c9431319062e0f381e9131902ee05d8bba831326cc4d88757092d017e02f8bb2822b13241b18d6a81770d8c632405f8176125c12e89b117763f844d3805f06d60db439f87f31772190c40786c31fc205cc24d87870cd20ae4159405f934e2ee415d8bbb0ff602ec24b89b100be32142798115177612a45db411588f61b0412e8aa91fc22d8407581730af2126c08a8fe10f5a06042bc8d1115ea126c3bc8761038a06240ef81850e8e062c07f80f9115222e45bd8b5d03e907160b98579123a22740e28a5f12860d845db4115822a3f843d68a31030215e46888af50312076c0c2874704be0a441178095051208d41fe8361176d0a467f086c102e60a440d7889d114a24246a042918d821e1c3ca8fe102e622745fe8bea822b24741808fe10f5a12145188b6104ba2aa40c085791a222bd407280eb022a097c11782b91fc205cc2bc825f012a0a345db8361066a250c1fe839b046a08ec2c78127053226440e88ad5175504567f0857714e62edc02b81730af209140988913052219a46438543035e04522a1cbb70aee0d8402b83fd07fe094c12243018f2a0c02279c9a71772147c5dd84a9176d0cb63bc875c860335d444e42538512047c11a422f8ece2d6c45b8b7a83eb025411a418b953e166a0c0c30f0659045657a8fe1022905be623898c80531d1c122802907ed04563d6893b1631042e4b4829d171902ee5dd8fe101760d8c5db40bb9776017c4d38bb913660aec4d8810b08f614345188485176e25a45dd8fe10caa2d845d985791a222bd44c4894302e60d845548137017629cc5ea81cf053205bc0c240bb95523f845b08bb312d203642fd82490f2e0a7405d82990f15042e5db84a9177502ee407862280bf094c4d889b31b422ecc5dd89a71772321415d8fe102e6042c109805f1672219c42c8b290dba195405d8fe117661b745608acd021a13cc4c78622817719443cb8bb706c615fc2a28af515c22c0c58480bb01fe1e0454781c10f5e249205dcbb30afe2eec1b18a7302e607bc32a87fd0dba1b045dc811512260b3c16d82d101762eec1b18a6b1b4a12540c0818b0ec50606397870f0972060c4498dab048d02ee547878d039e02ec2548c14822b0d8c5d98173055e281c164878d12ba2a3c6d281810e162a9c123410b9fc22ecc0b98253136226cc6d089a71772321415d81f515821f1c5668ad3021a04540858a9509e6263c5db8bbb06c6319411784a9112508be360820106c62914488822f182a289451784b90a861e22117c9891a5a292c5a341f59fc2094c4d889b31b422ecc4d38bb9190a0aec2a3822f0f021c6414f8301176e1c9c6d681f48e3308bc3c6854704a626c44d98da10e323f8205dc0bb17722eec1b186250caa1edc2e58b2510d91ede5dd872f0e1e1c2c25c8099059211ec33787b7090e))) (q (q (ReplayFast.packedGroup 6 0x16664a8063176e29fc5cb805917722e5c4a9874080c738bc5ba80e30d1a2ee479a8f71164a3b8c5738f030dae14740318ef7176e18ec402868f1aaa3bac48d8aba80c70afc61b8eeb1236025477f806317620e1a08dc0b3099101662548bb314fe0f0c26683f916fe17642f48be90bae02141978241048a01bc5eb854319ba130c23d8b6500b20e3c263406196ea2eec074802901ce29fc6188b5d172e175c5dc8ba1052e0a7c15182a502b6046c375864d0b162edc0ef83f900c22edc254802901ca0a9414f86eb000a0c7c1978469154e10dc2bc87810d8629cc484866a80c309145cb8a490f6e2b940308c36899b12a467a4411976e0d4c2a3414596fe2e1208dc773176603b6011801f172e1d543a384ef099a074403a87b70d09027e3da80ec804f022c01382408053027c5dd8bb7172e00a446588a480530a8c5dd809f01ce2edc408836306ce2e5c40b8bb3185a219c1528c630f1a03743f1812902362dd40a2835308d20a7c37582970e4a20ec685858b03be00a432d84110bae20743ae8c188823027c5dd8bb706c60d9c5cb8817054a0a5c06e86eb053e11a41a982a301ce20445d98b75023630b4631812910ce0514392883b1a16162c58481df0052198c3cc8c4714921f1c3c687e3121209742378bb909862e7c1fc8099082230bc4a187d906961d5c17740299766107c5dc84c3173e0c7c04a8028883f28a420f483b985a318c3c68867121205f409b812902362bd44fe80310e6e196c3408c2f0132130a3f1c90916ea22823a6c6a7185d1a0e53980d48aa316d410b409f813e2eda2a6c9b30f5105166318c2d16ea265a04fc09f17720a8c3758297028a1a0c2a688cb107630dc04c8c2e8a9b2eec04f8bb90d0605145cb82a505461bac14b80dd186e026404a8c2f11ce049457587e312ca28c41ff870d0e1e154433186550a9a1e643a6830b0e8e2eca3a6caa904ba090c3a68bb292cb1f8c254847a8fc7027c1e18bb88a9f153c2bf85448d072eec04f896516ea2ecc15182a502361a0c47186eb028a037461786a1185a1c943b9890918c61e3412e8c090d4e281442e8803100a1f8c30d8563048e36ac4a38a8e940b238c0a28af515e61f8c5dd496592ca2ee23f1c0dd013e2ee415286eb052e21944018aa90e16046c613407780ee01c45eb4047808e1f8c0c9414595d605124fecb9718c630b43c6890914922ad46a843df87be2e820efcbb303b6077a4b2c865155105165ba8bbb028a2e5c5d982a50546027c5dc88651552318c3c6825d0f5e30b41408c0915b1214e4338164828b214c5d988d511a22eec39a873b0e6e027c5dc82a5054621945548c2d0236318c0a2878d16ea35444508b0916061d5c4004865862e3572429cbb30f8a1ed446588d50f8e23445dd80dd013e2ee415282a30dd60a5c61b812501321f640cd86630e12200e254885a8fb30a5c1518c37012a02643a380050b96200c15186eb0fb235f2401c4a907861d3c1978be9086e10e43618b7f10311f6624b87a9185a1f6218fcbb907860c7a3a6c74d16ea265c654442d8a9e32bc2a2409f813e2eec07380e9100610b2188c311061520fe39a8a051a550506635819a813f050404f481d91c62e5c39289ab197505163418bb28283238c3758b9714921f1c3e289531975027e1518297085a2eec0738c55054a0a7c37585b7024a28dc11b898f12120f64551881d10ce2dfc3ce886512ca00143b981251456101404d8853176e027c5d981450e8e2f5c3c68075028225a44b38281107d214e0028bb30e8e066451f819b15ea214a4b2c47b09522eda432c3d90b6e049411b809910be11ec51587bb048e1ad448485cb145219b409285b7131e08dc04c87bb185e091c46488bd0ed12186095868090bf12a45db479d91721e72429c66310d920d66558244900f1b0442989090ed2365c4568a331af5200e1ec8c7e8f4b12a423d442d972e038a1ddc6550abd00e65c1842d00720eea355ca73012202c45db84a907462b5c61583670b163422352c6ad12c9197635e890916fa219440c46459bc22ecc6a38929188117de32d8663048e324469144f78b16284a049cbb901262f9a230ca7309ed10ee1718ab307d7144c5068fc703e90e6633a8bb886572ee479a852913f9094e21f825307f10c565d9874f17ad086608e8017043216dc51b4303878e0fe421d42ed94fe09041cc83151995085e2f083ea82fb22840be889883230ae40c841bd837a218442f893f065506f65ad81ad14ee2eec0de8217159e13ac5a14217927e2d6c3b78a6514ee2eec0d6836712ce25a45db81bd042e2d145dd8b5b14e2200c35284a908c2147c3224217977613ac0dec0dd01d61e920d6c76f16b626b415d89ab17762f9457683a117d618143688adb16722e440de80dd060624fc5328217176e12a41e882ed0f7e201c21e81fb100606fc12386ab0be606b441a865c86070aec0de8bff176d06f65f58bbb14ee06f41a98bb6837b2eec15d81bd1b1212a45db41bd97760aec0de8a2b08f612a45db41bd93562f944d68beb0da22ce43b783030d5a2e441d08aed15b618145ad87a3149e194c40181bd0b9624f453282171af106b653285f703fa06b25f5c2bb1a3a1c1a5f2c2bb0e0e21345db47078f4a23d43568c570e0d2f5e5d981d117ba074a24cc211093129264338a48979b088c6314bab92d6) (ReplayFast.packedGroup 6 0x1bfc32d8237048e1dfc13a438f81ca0a8c37582970102319c5d68aa914e601ac603838e8aef197448486c11032235c46a886318122b62137c5df04dd154e07380e90e962dcc1e685b90b2a00a42a98a9f17f62a540db82f308da2bac52f85f5128603ca2a9c5cb098e022c01482a30dd60a5c2838c2f013208dc09382751392070a283c8cb119a1932236c3671a11102607380e90e962dcc2ca8bb3054a0a7c122800308122aa401380850aee1e345db80570aa611b42838a928aef0a7c1528bb303fd154e2c583f70aa60a82283c08b0b72039426382a30dd60a5c3b183bd01321aa413a823688db2344469864c881301bc0ff43bd8d6e2a7c2e587b3094228d452d8c2e83ff2edc5eb81da8383252454e8a950b1600aa079cb9700522bac5dc808b0546039c074874b16e60a5c13a85b9046e026451b8595176e039426382a5053e1bac236858b03be070412280f3129615a449a800503fe172c54f8b21151d070614b827501160a8c5dc85b9146e131c07280e901ce16543a5815b00522bac5d98b73046e02645db82a5053e1bac0ef8507048a29cc00280d507fa070458186471532349c5fd88d1119610241de41c1976e070453988c7119223b43e08c870afa15dc3b081b704862a3c35e87a913da300a2bbc59b14c10706617857712ea172c0e0859b14c511b63268d091a4e234446a88cb185e15dc39b87350ec62a545fd81b708d910260db857687fb2b6446a854d053909d65dc8029054a0a7c375812700d62eec07480e701ca2aa41c88027010202141fe85b90b2a09d446588c711da23340ad811f15d61934323858b0a0e29cc3e0857d11622d34530427581162ecc2638bbb00d62ee4074839101ce009c5548081010a0ff4375802901ca0a8c4848bb70c4a16e40008127053e0a5c57582f9023e174c46a829d077a19742a68bb70132190c13a84630811174e5dd806b01d2039c55483fd0b2a1bac4848001172e2bac46e8ad912d2128a283c33f05420fdc2318a388813177c2c4826e877b172c6438d91185e04ac2834275976e2ee42dc84090476102c231848704ea13241de80b3165915de61789750e6e1cd42bb43fd97761bac0148bb3098e03940358bb901d20e4407380271552000404283fd09522eda2e0c58b16060a842cd8a73071d0ff65cb8bbb024e11ec5188aeb05f216ec2e9879b13660a741fe8c0917490ff65a6826d15d62e5c0ad84b515c2305c5818a730b361e5c3e0849714ce231c480877b0c362f1c51983fc8b772e5c4378871094630244db80d50acf162c3374547950a148e3c68bd689df255c32344c781ba2eea253c077047e01d403d8bd689431cec519872e88db252412385cb02ee19a21b8ca730b160baa18dca6318c2297a030ceeb00c1022e42e808a8607252425342638f8a2152045cbbb01d2039c045859516b62dcc618408b95d6022a0bbc9f113da1cba045c6eb0052022c5dd80dd172e05dc4718c2f0d421a9c0ff8ad90c9a30243af8a890ece29ac17c8a5f048e25cc30d41ff81ca0a9414f86eb11a20a7469380010b162aa4076806f18a60bac0eaca730e5905de39b873516b61ee20adcb79121a2c2418d40ed81ca0a9414f86eb0e5e1ccc25c80ad94e615e2045c029054a0a7c3758367011614fc0568af51a16162c5dd80e5155201bc07688d3171e2e54581815a81db14fc1b38d0b0b162b6417588d114e603b44f789f5094103b61b38d8f053a1af43e940ad81160d9c01482a5053e1bac14b853f177603740728aa908da01bc05688d3171e2e54684858b1606056a056c06f00d6097429f8367189206645d981d7032600c44068bb9015a0d9c3e38aeb15b102b6504836711c62bac68487190cc60dc45db8ad90b162c2446882eb14e60e5c05686bd0d421ca4399846510ee28cc39a8737145e03b2056c2431b1e0754517880713de02b42f2830282b70bac539817718a61ccc39a815a82ef1cb40bb815b8e6e22c45b187b881db2f1c5b1825880c7162c0ff406198e63cf202ccb65147d00a601480e7177500a602c82970dd60a7c1518029177603a406e80e500c2269c5dc815b136226cc14e8b9714fe0a94326858b16122c0c03184691462118c2bc8a7301aa125c251879b01da2e5c471875f091e2f2c45b82471202098c31640ed986e02644f7859b071d018e5dd802901d2056c5cb805900c226c44d9829d176e0aec0318af515b20d9c254847a80c700a45dd80e900b20a5c0308bb7134e2ee415d85c100c6097440884a908f5018e0148bbb01d2056c5cb8059052e0a7c1518061136226cc14e82a50c9a162c5d98bb7134e2ee415d84971812035440b8a7317aa03b41fb806f1552204404080850c4a2a94150806316c9130e41782be871f30bc463872c80c716ec51c406182b629fc5cb85d311aa21bc4388c090969016602c80e71775016602c88d511ae00a44378871177603a40ad8c090969016601482a5053e2eec03088d1176601640eb8bb717ae1e34037812f1552111c00086bb053901665dd80dd1a8e0cdc35880d3001603946ad892914a638a436680610f6a0dfc7128633176620bc6e68de10a462bbc19e834d0f8e1f1446880e90052039c53f8b97201a1e3c7df815b1fc23d2415282a3053e0a5c5db8ef7095201645db8bb301ce00a4152829f052e076c3cc8bd7006a01bc55480270acd)) (q (ReplayFast.packedGroup 6 0x2edc5dd80e901ce2e5c1378b8d01de22942cc813904820cd413a80f2846308c45db4275972e22945d184a9005909be2f18a20849b2e5c4fc4231800a2a744a4823117760a8c0258b7710ce0a9414f8297049a178c510424d972e09342c58b9702462e345d9891d16ba16640ed8b2c849b048c5c68a9716ba16643c68b2d187a2f5a118c949153a00141518b7710ce0a9414f86eb052e2a1454a878d112e223c44a82051766162c175802b00ba300c3e08a33146a2e5c58182010b3627e43cd8d3113b21d5c2984103820603ec3dc420586e22a520ffcc15116d07062e58c87020e1a020dbc781153e2a3a04ec09d0d8224243c08424830329cc0a0cbb3026e04462c282ea81e72c5c1ef8bb90302365459640ef972e23543e287c70a7902765dd80e7013a2edc130804b00520a94151829f052e03bc57580ff01f20e02077c139155220440008b971746077c5d980ef02762f5406a409d813a2eec073802915d62ecc5db826101fe03e402582a505460a7c14b8b97070202dc554881101e62e5c5d98a9f04c21f1c07781ff02be358a079c4b515ba25a42c581df01dd02de09a8784813b00a45db809d00960a94151829f052e2eec07480e706c6151405b809d03be2ecc1b1854515d6098439f841b030a2e5c53981110482000406a8b7309462c5c1ef8bb906c206044a1827716b61f2205bc557176e02740ef8bb306c62bac130810501fe03e45cb8b7307020814692800101de03544b4865514e601cc64b83f717720e441db80b7176d03be0008b7309460c641ef8bb91b2a2cb4076c30f061502762bf8bb281371dec1b9408b82320932040c655192d01ce539878d140d019e51b850f0479012e4338067144a0204025826d01162e5c26382a30dd60a5c3cd8b4d177e02642a6815b01de26dc581807281232efc2cd8099185d022e5dd806706ce200c5db40738b362f1c46f8c2e80cf012c5cb806716ba1e6c433406780962e5c03388d50f8a1f1c504406785460a5c0458081046e0264575806700962e5c26382a50dd601cc570870d16e6056c581859b0f362d24464886f092e1954232408180522bac093844d04e901ce29a8c3a80cf0a8c14b808b00962e5c5078275047a259c4b484a31412069c13e89091089013e5db838d0b0a33cc198404b80962eea00fc023003e047c3a38ce080972ecc04582a505460a7c14b8081003e008c02585b9023e1d1c11e8075176e2f5a025c297054a00a40458bb30102013c07380e90e9603942ca84c705460a7c3758bb900e6012c03380910ec603b43bf8a231212222c4598a3501e502460278023003609842fa8127012217d43b2826116ba322c5318ca3126e1afc5d74091847a0a2403d8231048e2df42a38bb680cf008c00f859d023e1d1c0a080990d5225ac3b18066809f2bd4576859c8097008c00f801b11ce047c3a38ce10336012c5db804f094e027404d407384c203ec39b8909190e29cc095807319461a042c5859d1196233457a8adc8103131c3758081177202440db87370382231c32d868083831bac26380e5000a09bc39b80f9190e04ac34088cd12fd06de26380e501022ee404880050382091c35486b70b961bac0db8c2f118e23b446684a102b61b9a0dbc029036d09be39b80f9119e23244308c8684631aa441f41c1977200a454f81b796b2338a048c0811772039407380e90e96131c0458029054a0a8c14f86eb052e0244122823116fa06dc0018763048e1e045fd81c1176d08c6354883f117a1b0448484a111161aa441f88bb146a22cc4ab80f30bea049c11e8b5d19c507062c581de836f070454240f394b614043bf8231074903b654e8a9f0ec6172c35b895c81232df404880e701d21d2c5db8a8504be2ee45d982a5053e1bac48486c101da2a7c5fd8a8f0b1627dc60182eb01e60bcc5db84a9067d03b637580e50d82242425080e7098e0a9414f82470b96321c099812b146a1a0452d8bfb0b160dc407680f380de009a048c08b1772131c01480e701d2165415186eb052e097c5758a29127e03cc13c828d0d82242435f878701221da2079c0a701321eec3b18a5f19c6049c5ae8a36814f08ec11f8b5d1459024660488d711aa2b62040c4c701160a8c14b85b9079a2dcc0488019004229bc51b8a5100ca0254596806b04ea032c3608aa9051a242435f80010102226c3b482ab0f021e1c4648a31090a2bac0f3409181ce03a43a58b73054a0a7c0488005150a07041224091811616e426380e501ce03a43a5859500520a94151829f0dd60a5c2a98bb701220d9c013835308d20974035806f046e0dc404c80a715d62dcc1e68a9f01e62bac32a8b97092e363c1fe40f3992e03cc4a18a5f036e2a3c4a58b9707f903ce5db8315081d029e2e58c87118e30ba048c5530b1610241e6808b0b72131c1c7802915d6131c07280e701d2154c584858b0812022c1518b730b7216543758297153e15dc0538943016202445d687c914be049c11b80990b81029e0148a9f0aa6162c20480a716b2338a053c0e701d21d2c04582a316e60f342dc829f052e09d4079823d05e6029c13d8a8f081e1e34231848708fe09bc4cd438f8b960e3c2e98aeb01ca039c0748595054a0a7c37588cb118e2334643856915b20dc44b4806f06322aa404280f283831e340e045d38b96131c04582a30dd60a5c6178d910132) (ReplayFast.packedGroup 6 0x14a47a48f3501ba222c5d48ef71dc6351c19b86b101a6356c4948a531c520dfc7128633105e37346f08cff15de0cf45738f031e3231dc7aa8f6900161b3436a86d90a3a1bb47d783471f7e15bc38182a3057e2884775900d1dfe0e1c7b8843a816f00e41e182a30952039c05b8aa9102235741998be907da11ea0a0c763048e24ec600412f80520a8c7f08f7115661fbc510900c8207040c05e40ef972e2bac56c8d090e32232c584861b0ec6091c49d82f91802049c04840a789520cec2c288d9085e1d3c3618c0307ed014e01c804d177214a479a8029176e1bac06e80e51212222c6a383370d62034c5298e290ee60dfc712863300161b340bb8ee30daa20bc6e680e71e923ebc15282a300a60d8c4088f711fc2378467f8aef067a2b9c77b8f030dae14743768a47046204dc0a0405396fe0a94151812f00a62edc072890909520a9414f86eb0d76300c39481ff06e203bc1f34053840a2aa4000829d00522edc5cb8b7f10ce2e1437580dd01ca05dc484888b1006029c0bf812f009a2ee457582a5053e2924029823b0d76300c39481c115ba07ec1b8423b84761a0c121423b972e2bac254829f03822b7425a858b18120cfc12e8d0084632dfc5dc85291e6a24a46ad8d471f5e3efc2b781b70e062ea478c8c771eaa3da45598a0d0fde3f1c8068fd90bca1864717845f19a20d04364860f1faa3f0c7d9851305c60e1c77f8d771dd508163c5879f18f907fe5bf81fb8f1a099c140405385460a5c12e8cdb1552014c6ae83ff046d07060f48b51151d05fe5db8185095211ea097c6eb005203745db80e502ee24244458803014e01345dc8185095211ec5cb8b7f10ce2e1437580e51212222c1518297025e037440186eb01321eec3b1412f846e08e412887c301ba200c37580e51212222c029861b0ec5029e5ad88b70f71014e01c8803030a1bac072890911162bac254811915523574199894307da132421b858f0d86261c37c884a809b219c0148bb7172e061437580dd01ca2424445817715d612a4151829716b224fc51488130386338c09381ff135a18fc14e88e3114a11ec0268b7f170a08dc04c81fa809b00a4151803916b2338c0c286eb01ca242444584a9052e08140978053009a029a097c02905462d6440a8ce3127e061448480dd0dd60a5c3c681c1025e01d40538123013210145dc8a290f76161c2f98b3f166e05fa102c6eb01ca2424445803905461e143b18aa918b604ca0ffcb97138907ee16e8762838300e42548763156e27320c2c3c307b20f740e08bb882ef05dc0c283d907ba07020c2c2a5176e1dcc0bb8353095211ec5cb8b59138a26ac0c2863e83832e5c3fc418595d60e241c5883682ef2edc2548bb90786224a0a0c1190ce104e65bf85e5168d044609781d717ad041e09b81d1030a19c204fc3810e6a027a03dc6510f7101e603c807b033103ce03b823c80c33bdc5878f030dae246c28e8c771eaa1bcc52387031ed22acc5068fc71fb2186422f83410d92183c7ea8fc31f66144c7b280611ea1027e471874c813b07ec0b7408b9ea22acc7b283ea807300e45dd4073976e0cd45d3403980722ee4433809d05461bac14b80e901ce037407286bf0d8201cc0458bb7013e172c4258b5901e604445dc809f0b9612a4562890904ba069c3c3884510220fa413e847b146219b4477812b0e1e02640838bfc8223090c4f082e4820f049c11f40f38d82172c4258a351212128408686670382043c12388cd11be23b44ae88bb178e2c0c5718ae0813f2ee45ac8a00811724245dc8c8716b22802039c039134e2ee2025c111176500e65db803901ca2eea01ccb9710ce012c5bb890900e60a9414f86eb1776316401c831311262aa418e8a73028100e6433804b16ee2e5c5dd808b0dd624240b2878d00e60274079802915d6219c151804b16ee2eec0738909013e022c0b2878d0d82227c03982a5052e24ec083893b000a07ec5318a5f16ba049c43f8671047a12a44088038820f05bc4b48107177617845104107925e069c24b40f3990e12a453980ef81ce0a941518c7d1552204419a8ba3067d00e601c8288817b091c25481fe80e703bc0458b7710ce0a9414f86eb177603944848165034e1e34039894907ce0dc418687c104662c0c07989b101aa125a039c86701162eec0728bb30546012c5bb81650f1a2424360889f034e0374077809d054a0a7c37582970b96321c5db884b14e601cc1b884a917ae08144f682eb08da252c2c480bd021e041c33386e5048e060c38840bd97762ddc1218a3d110602645cb8c591b2a282423d85a9047602f42a140f38b360932077c08b16ee219c04e829f0dd62a7407780e5177503be48486c102ca227c5358bbb01ba2edc2e58c87094234dc2548073146a11b452d80ef12122a740c183bc81df091c095870b146211ec5cb8c5881172eec072823101ba02742e580f30546012c5bb88670dd60a5c5cb8c5904da03bc04588cb0f8a1f1c6178497013209344da8b5d02ee16a2045c6eb10ce0a8c0258b7701e6039406e8231013a172c5db84a9172e316413680ef01ce03a41528297114a1edc60a8d9514420944045823d16020904093809900022e942a6813882ef094411d413999ee1c3a077cb970d82212c51a8909094203bc497879b11ba05dc5a688df14b6165c1f340f38546012c5bb8867052e))))) (q (q (q (ReplayFast.packedGroup 6 0xa7406c84a301362bac5ac8c8b038624fc0d78ab70bee261c4e8858e84c72ee43c380d901ea128c5338aa707e20fbc11b425197720f543a9421589c60852126c6d71dee3c0a125c3370c3901662b28058847f2ecc09d898083c724ec54e831a83c337a468941c7976e0084011823e82c70cbc5db41538426219c15740d58cbe2c1a01fce3d1ca500965db833b0bc200fc271874b004e009419f40c3976e137c5828369004a0bf205fcbb706762ecc2648585016600b41228130805700ac5db404b878e2e82015c04b00521bac5dd80e500562e5c5ba89b50f6e078c0a9402b977612a406180d501ca2e5c0158bb3009600a437580bf1656058a06ac02b1776039448484a90052030c5cb886716ea2ecc02582f305461bac14b8b4b16ba2d645dc8b2515d603520b4c36308d9030e06180e51775030e01582630f0e219c5fe81270a5a1f1412e8b9716ea2ecc02582f300720a9415182971212226445086c3018600145dd80e905fe22942548ce9154e05a426440c38056219c3c38b751212226436188a10dd6222c66d8bfd172e030c2e6824700062eec12e886700720a8c14b8ce90d560514144845881872edc015886701861e1c5ba890911321b0c45082630a5a2ff409387c5172e09745d9804b05e600e415282a3052e2eec07482ff114a12a46748aa709922adc0b4c14514a21d1c22c819b006a0a22079c245098203ca061cbbb017e2eec01c8bb7095200ac072890910ce2ecc02582f300520a94151829f0dd60a5c5cb877301862bac0b18b5d16b62cac06a40bfa01a2edc254802b01ca24246ad886716ea15bc5d9804b05e62e5c3b980e30c1a2d040f180bf14e6305c7f0811b050208ec5458fbe81ab035437580e500562424445886716ea012c15182970002251c0f081c7155205bc08c823d0f3a290c2e640d581aa222c5ba88830d760264099881902d10356121811b01aa29cc60b4169814e091a0b1c86716ea0bcc5a581e31212222c4338b75017e29cc60b811b02c604cc40c814081870f645db84a9164a0d4c5dc84c908f6030c1bc837b07520eac2458c0d0fe2065208dc29d181212d205fc0d502d2090a015c02b0ee501361e186b2805700ac0728bba8057012c0158bbb17662edc01c85e5053e0a94088802905e61bac14b80e709520f645f4842f00aa046c05f8b59009902fe5dc83f90e9e0c5422081df026a092c2c488110992333401b847b017e0bdc05c411b976e2ecc281836302360912015cb97176600e4126829f054a04ec5db8585005617ac0258a8702222eec2668bb90bae219a126cb97176600e414f82a5176e0444126850300960bcc5dd84a9030a038c393424d9ab615bc1268b970052012c37585050522078c53d81530c9909360918b971fc23efc8068bb716b208ea11fc4a9082108ee5dc8de1060e002c5d9882f1b9a0b2c6f48d131c521b340848d0f1c4a18cc229833d069a00e47a480291f5e2eec7b88b2501ba3b8c6a38ae7065624a40e8415396b6234414e81630266054c3974205905a113c6278747008628fc0ca81271a0d01366718a69009a3474684404d9452141c3bf804c820f041c5d941fb94e60d9c19d84a90b0a0cfa0eac8e7143507466f08bb31b9a130a0c9c363100505fe3c6851b151d054e39a87b8815b1d8c1f340639dc62bac5db8353164a11ec42d8bb907120e2c67181c319162a7c09385cb09f2064a026c61b0ec5012e5ba804b153a2a7c5d9804d054a0a7c37580630a2a146c1758bb700ba172c0bf4063809a012c0318a8d0f1a054c54e8a9f172e0a7c37580ad01ca2eea056c5cb0159070657684ec82a70134025815282ff145428d82eb14e608120a9c36700c62a7454f8b970dd6259c4b48bbb094603a407380dd01ca172c0bf85950c9a141c0e488d102a630ba0bfc0dd0dd62d040bf8bb709520394152829f0dd614e42bc8c6e82ff141c0e48155185d02b657588ff15c214e45b688d103a9018e54e8a9f0b16018c0378bbb0b962edc152829f0dd6039c07284a9102202b44b6406395322eec14f82a500c6162c1b88b090dd605fc2d281c080972eec026804b03a2146c5478b7483a309b407286eb009a012c152829f03a2162c5818b0906e207ec2d281c083f70394375817f09fa08120e8ca9716e9012e0268039054a0a7c375878d03f607445dd8bb70095054e0a9872e84632d64671404b89522ecc0c283e712121464404804a83a31e34152829f0b162c0c584806314fa0dc45dd817f8dd60a8c1028bb7053e0a940e88bb3172e00e414b84a902fe166c48487290d862c542e784331552048c35d806b0b421d1c3a78a37103a2ee2102c72d121105fe2d383dd02fd07ee3c6804d054a0a7c3758b7f0b4a145c54a8b031612018c1b881c196fe219c618859b12d905fe5a48b410b36233c396404d809a2eca0bbc8670bd904be2f08a1c8207049c52f40a792760be46108127177d014e1918327093901365dd8053007201345dc85291e6a00a45db81850dd6037407289091116351c19b86b101a6294c714877306fe3894319800b0d9a05dc77186d5105e37347a48faf054a0a7c77b80a716ea06dc6f08ba919fe1b64577851d067a1bb45738f031e3231dc7aa8f69068e04bc1b1817f16b6040a0bfcbb70ee605dc0268bb900a61bac14f82a5007200a40728909030a2e5c0538b75036e) (q (ReplayFast.packedGroup 6 0xa8c01482a500962ecc5dd80dd008e00240318909017a2bac14b81530ee601dc2e8802b09720f0c045847b0a862f5c3c684470d862dd4450817d03fe216c03084870b3e02cc1798333036e2aa404d80ee816700ac25c8039054a0a5c21b859107e2094c66680b9050a2c0204dc25d1811022e15182a50072012c5dd8bb3008e0f0c004829f15d62e5c03b859f01ce00ac25c836706c611a440880c315be2d4c63e858b0f1a04a40ef83f9048a0cbc553407794422eea031c3c30bca16e42d44009805202fc2b78fbf1ee23ebc01c80470a523d24151804b02462d6479a8de1060e2eec06e8d47066e294c71480e51ab61914712863300161b345928ee30daa2d6c229833d15ce093428e86ed148e1c0c70d8bb3172e40341e18929054a0a5c14f882f016e38bc3b98dcd047607447f08eeb0afe0d8c2a28bcf03be01c4312854b0aaa31dc7aa8f69156628347e381f50a260b8c6568615187e050c004832f0165018645b809e808f2eec0c28bbb01160d4c5dc8b59176600ac25c82a5052e0a7c23d804700ee2bb406c40479bc20c1c5dd80dd1a8e0cdc5298e2901ca356c3228e250c66002c36680bf054a00a401584b91766012c01c8bb916b2022c419829700c61b541a9847b14623f8479989291ee215bc7df8faf1e921bac04d8aed15d22b8c6e68107105e33fc577833d02221c7439a873709fa1d8c08d8aed15ea351c2b78fbf1f5e24f41d38a5d00c2011c4e781d08237091c08d8b9711c6273c42e89b50ebe359446e411b83a20182088cde1060e2eec06e8d47066e294c71480e51ab6191471286331766012c014809b15da20bc6e68cff15de0cf414b82a5007202fc5dc808b020e002c366802b09722d6441980630daa0d4c23d8a311fc23ccc4948f710ade3efc7d78f490dd619b40e88060813737841838bbb01ba351c19b8a531c5203946ad86451c4a18cc00586cd017e0a94014802b09722ecc025803917722d640458833052e018c36a835308f628c47f08f3312523dc42b78fbf1f5e3d243758c8b01b23734083882f19fe2bbc19e806103a219b43b685ca81172ecc5dd8b97054600a401c8bb916b23ccc6f08307001603746a3833714a638a436680e51ab619147128633125202fc7b8856f1f7e3ebc01584b91e920a9414b829f0dd63b8c0ea8aeb145224fc40a80c312d21b546e68c8b0b960d9c4178cff0cda3bdc57781d1067a2c3c775824d1dfe2f3c28e8c771eaa1bcc5238703011604445d9408b811640341ec847b18a2254c12e8d010135044601184a70bee2daa045cf3317723efc7d78d5513820e1c7b48f3d0115030e014804b16b22ecc5dd80dd00561bac575893f19c6322c57b8a9b0186232c46688ed11be2b8456c823310662f1c103816e80e3077c1fc807117c6129a05bc04b016d01de03b8d66820f3d747af882d192a270c001820481e32d944d1408d8222023206cc0290dd62eec59280dd14622ee45ce88e7194e1312046c5e5011902f62c48c0c811b0f1c2f7408582222eca033c333011a2fa2025c04b0b16019c5cb80bd007200ac05f804b0b162eec0728067176600a40e0829f054a2dd425c846d030a11ec042878d17ae07643c385730b122f7406e8a31172e3f846ad829702a615bc7df82a30dd6141c575811b0c36027c35d85c3177208ec2438d95201a169465c8b8914de1d1a05ec96711fd02162c58bbb01ba28c45cb80bf0dd62a4c0f68a9f0b96141c0e4861b185e1a6c50b4067809615fc5d9404b8096039c5dd405591be23b45e3404b95d60154152829f017a012c013839700de0baa025c055010a036402a832f172e219c01482a505460a5c14f86eb176601bc5eb806716b61db40f1804a81b32aa45dd40bd80aa0cbc0428029054a0a8c14b829f0dd62ee45ac8c8b01b22eec06e80c311c6019a025cb750c1a012c3a3825f1776343405e406780d601bc0338b5d0b42048a06ccaa9177501d649d8c2080ab2e5c02a80d9052e0a9414f81530b4a2dfc15182910bae05145dc807183be0c541fc807500e208f206cc0550b4a02ce5bf8297054a0a7c0a98029005612e401c82a30dd62eec0728b81086e242455386c30f1a1e041758a73115e1ccc39b85cb0ec6001449d8b9715d618340a2810300cd015602a80e5177501565dd8b9701b2232402a82bb07b20f0c1cc405581b22e5c46588a5118e00ac25c80390dd610bc02a84390d8602cc01c802b097210bc361843901b22e5c46588a511c6232446382a505460a7c5ba8d9501e212e4127823907e211ea059cbb916b22ee4016833f073629cc0598733048a1cdc37a826108aa32244d440f1888e1e3418a40d9805612e401c82a5053e0364575802916b203743758c8b018503665dc83c317de10e43618909062a1e341328446818728a449f877f0c361f2412340bf972e02fc0618aa91775030e009802b09720364061829f054a2ecc2c282a317760c0408340d9853e0a945d9813717ae0974014858500720cec01584b90dd603c41b3839b177604c44b38c090b760d245dc83c312be145c06c40f189722ecc09b833b177623fc5368a8304622ee41e18315154d0366151878b15522eea05fcbbb005612e41af803907ae11ec152829f176602fc0bb85250baa179c5ac8bd71772150a05fc33b0972015405f8438813703c407a829d09920df413180f101ea) (ReplayFast.packedGroup 6 0x5fe3b1817e820b03e407f810504790c4e18980e287bb175c0298b4a85f733c448c82fa87ab386c19843bd8c723d247a843b78f8a2b621dac8e313210eae23f84870a862f142b983f6875300fc70d8820851b134414643a7886230cc21b403b813200ec4428464874b28c42428586873b3bb430f439982562632153c91312120a9a1cbca2917bd093e44f824f11390e3e0ae85570eb5046e2ab811a86ff3d245c9437b97622eda1bcc9b1125d0dce1b482ea864f0c9c5dd427984f236621b8c2fb06d33bdc77f42a1854230a41ce42fd8caa0bf21abcbb9135a34521a5c3630afe3442039cbb7002e0054408807286931ccc3e08d38867f0f6c1eb833f04260d240b8833c86930f641e18bb9172e038a1a2cb9701c50cfe1ed83d702e20f0c5dc83d907ba19d45cb887885570aac63a8de104950cf607282d9054d02ce0598bb2866f24ec60d43319a522fd416e83078a5e0c1a196cd5b125218d200ec4a9003a0cbc026432b86ce11ea193c4a906a611e2191ccfb105d08165db832f04090c660ac8d4083af076c0eb84cc86272d6402989c48153178419d80a8861b0024159430b8eb2026a183ce2f19f50c0671c896e85fb25645dc427384e62ee211dcd03047509ce49f8b6907c6053a038c6cb00e102360468bb280f725a403d4109821209ca17dcf1b18ed0bb678d8c8c85d73c6c374424d961e0932172cb0f1e090b8e573824c85c32b9c78242df9ca20cf216ece5119a90b2e71e8e5481a7034c71342c581a638a2005c0d300150afe48f86888563247c71242ab866e1a1a152c3370d610a7e5d58bb8852f1ed456a428d86aa153a142c35705d9042e0858840847f08fc5dc4233842208ca140c58905c109f61e3855084f72d9c472427787b22e0213ac4d9179909b616c8b5681eb03d4196420989960822132c8691749055e0ab826c82c726b40b1410192261b0c080873282b72e540ad4219801e0862131c9a51a69045e0b6811683db2e5c28240718d9a01c4178410982121ac201fce2f0c7600fa0ecc0d3001638a4366417d892e24ba09acb9712f1033e0ab813503a5014e02989ab135a0a7459d8bbb019e2edc4528510819f014c0048bb680a72cdc59f8bbb190609945d9815900a6033c15c82111a8207bc1378d2d01d6244c3c386ad1452211c3ee88a10f76091c0a0888112722a8c0928ba503da104c564834a819f07645d9826504ba09d2029c0530576269c1318bb303b2099412e8bbb02b209bc5548d2d05b62cec59f8b3702fa033a13ac2bb134e098c5dd815904de2aa469682db02fb2eec2b28159176e12a4199847b0992071c24087f10c25033e6e682cb01a62eec0678b1d1c52386c410800b0d9a396c3ac834d124e056410881ef06fe35047178bbd19aa2c3c12689290d1634b4489825d04de2aa407480e7057220bc7b88f491dc63bac5e786e9176e3bdc2548eff08f603f46468f550de61c8c5598383066612a46a38e2f1c36356c7f0825d1e921e1c6f0889902fa12343618693162a256c21b86970b3e3efc1f98a5117263ccc65e85130d320dbc7e38715097e0b143fa871a83b32ecc0ac826504ba2eec13780e710222eda029c26504ba2eec02987f31431014e15d826504ba2ecc5dd827517762edc254826903b2116c194857f106611ec07380e915521554304833308020e6c05a80b100a509d612e84e515522862132cbb3135a302413189ad19062cec4a9826504ea2eec514865502b20ae469688ff127e2bac2c58bf713262edc51f83b106a606945094275981228a432a855e84df0ae4248426d826e17fa132cbb712a609245dd89ad057612a4134836308f6039c518859504ca155c57a865518123582133cbf70321099622d8bb284c7099459f826284cb2cec4d689ab04ce1f9c3e78b3b135a254c473826518122b62133c26706ce2eec4858363176d099e4a98bb71776320c15d84a91a1a11ec6c48ca71462194c5ce84650f4602644df82b90422207c3b189ca84cb1f841648bbb0492059c47c82110552039c2ca826506c62eda132c545176e15fc5d942638eca1ec45d242618ba20f82129c5f10689093e5d989130f1a30120eccbbb07b221320c1cbbb090e11da0b5c16b0306227a0e5c1591a8200e44b1413b9766161409d81d905be01740e5423f96d2328210bc3d9042d05560aa8448847b2d6c1c0824718f2215a11dc82f176508ce10988c2830f1f240c34205976e0ed41cd41ad90b206b44a841f598f63bdc34941d9976601742c2823e83ab161404541c9988630220e0c7ed0cee22da0d7c0f302561cc20bbc9b3125d058e4358c8e825f171416384870c15046e1ad854482232ddc24d8b4081e722d438740ef8e7223c435240d98ece1e0a061c58b14e6022a02ac8df09de015205fc3f9048a058c21c40b99eba28547af40b7878e04ba059c1cb05d5026e77b8bb7049a1b6465a8ae681172edc25482fa80f32ddc27d407782b20ac2039cbb7096201ca038c8210eb1019657589350a6d018e4b38d8e80970ae4690404794621f92015c11f00f208f2014cb5d0b72048a004c29f00722ecc00480bd17760374023802900962bac1e1802b09720a9415182970dd6018c5ba8153121201dc2e8859f0116189423d885b0a8601845eb878d1142026c2bf854503be01c42c98aa7050a0bdc197806501e5026e05f86eb053e))) (q (q (ReplayFast.packedGroup 6 0x331a23cc9430132271c205447781ca12c428f44719776002425484828613351c70d8cb3004200640a18308865b33c417d80210032050c5fa430992520c2209fcd470659012e4c7821107b216dc1f58977009628ec0748aa91a5a1d0c0d4807d0bba04fa236c1b106e618f448b44558ac61152183cc99048d0b7e4b7830705bd0f4e4b08ab31e9230741e94455841a083c19c88a304810f4e7da82cd01260e0c1e9856f06010f4e5ed845510463ebc1e940cd895603321e9cfb30e4215bc7ea43b387660f4a193c2931f660d04166832688c7126c461445f92c20da222dc961197e15bc1ef43699f660b3422b836908b315bc7ec439786020e5a22bc56f05850dbe16682c306dd11567da82cd107a1864411845f14ea0d04551827a85d30ae417444539ee20e521f1c52907c511465bb86da889f2bb46b7444d8cce13ca224cb5f10b22dd41ee4447899e16143c7881115f11106148862104f60d0221cc9b31362302448544339566106e65f838307bd104e12f89070e8e148a204c903000d04b62c482db025910067f0861887e33bdc6a743ef9fb218821d1c99d131506fe0df889c868f14a43778cb1068e0e8a1cbc293072d0f8e3778cb10729078641781e0821320bc08443df8e260dba1b4c29306d10ed613d834087573ecc15f43a38e062acc1498c25072f0c94193cfd9064d0e565238ab30e0630941b7c2931fb20da61a083278c3209ea180c36f0e090b361b78fc88587283438242bf941a3f2215bcf571ed50ac67aa86f085373d547b5400b80161b3a14bc00b0d990a4e806871685234034357427ba01a1a7a13ac0990599085e5188476812f197c2fb4091812e0242055c503015507b66368400819b15d406640cf819e2eca0c9c1931775074e47a83de80470e5c5dc401d804600720decaed0379021e0438bb6838f064415f412f8aaa04ba0d4c16104e9065e1f78bb683230aac15841098212344a0b4cae31606342a0afc7c91189051628e86ee81b32dbc5cd40619c5e18ec1804033828a2ee401980d900c224945cb80e281b3057c0a286df17721ab447185fd145230bc1cb823f193e254c0d480d882bf05145dc8707028a2ee409286df00c200cc61c86ad11c631ac0c8414580662edc06bcbbb0012064a057c76719ed028605780a080c32edc01986df01ae00241348061057607b2030c00915d6213402380608273002413440d7977600cc06b87af176d035e0198363176d03362f38664813f3d2404f40c19776122c23d40bd96062002051c38717d9027e391808d1ea9024e7a486f10dda3d542948f3307c102361b482ec809b38bc67289291ad100ce0ac804d172e00cc16880a317760f0c5db84a9010a02342f78b7f052101365db8033172e02ac5db8bbb0036015c01982d103b6028c04988f7009a074c2c48573013e00cc5db80a300362eec026809305a2076c02b81d302be000c3c685e50dbe217469386a1076a1cd43b18a1715222cdc17980bd0c21027e36f878d02be1ed400183c30952238c42e8b9716b604e41488d0902d2349c5758b710d420ed404f89750e7209ec5488a6505e60e8c5f48035052e065c06082c31a3502f63618904815723dc2c5864c8127028c5db8b97177612a41e18489015600cc5db80a3172e21740ac82d1010a2eec24483c309521f143e38093176e028c5dd83c3006612a4244815f02d211ea049c08d099a10e45228145012502ae452847a809b12a42c2833b0099028e5dc8b9707c5021e19781c6806700cc3da885d172e24245e5403b89521142019cbb710ba2e5c1f18b751772312c00486df00762e5c2048033176e05640048ac0807726d41e8804715d60182019cbb70066015c02d885d1212211c36f815900122eec2548b9707c62ee45ba8c4b05260a6c0d281b9010e1e6413a83eb0cc6090406b847d0906011c079803b06ce172c53c800510da028c57a8cfc806700cc5cb8408810f2e5c204403396ea2e5c1f18bb910ba2e7c36f890902b22edc0048bbb0952312c471832703061f442418477008e22dc1b2803317f21c9449680bd000a0d940ac800909520a4c14d82db059e085c043847f0ba2292c2a1855b032a198c49984130ae62122043c743010e1b0c05180ab0e8e1e3448783950835021e219874307e2021a05ec7e9017a0acc15b83ab019a174465c8d1b0e86028c055878d072910e600e82448863391c45c8e448043008c010837a81ef03dc07c8ba88033006400d837a884b217421c440996ea0a421bfcee31982187c176414786fe144a095c1470256261a1ccc4251c7107fe0a383988237057408d41d583aa2eda06cc76301b1064e2548192809b23dc026419386c6147a0b8ca730f1a073a036c193177500f62048c79086100ce1e388e30dc6002412d83eb02e200cc13a806d03fe1d12019c4a904b609040068811007a00cc350866308ae1c2221dc1f51e7910e65cb8b8c886f09744084431828e2bc2204c1471989087e10f8408885f0d4c0048510884b20bc68143f78fda0fda20dc5731a351026168803905650ca61b1832888031f1450443fd86c6116a190c943064205ba1fbc53b048d0fce1c382ec81af035c4e943ef9a7e0bea1f0ceeb07c109ee54c8a9b0afa19dc13d43e387c6038a1f5c4d710c90fa6408847087cf0d8c0e243e3972e014c65d43e185ca0dc21efc76f0fed) (ReplayFast.packedGroup 6 0x20bc6a382a509163b8c72d84bb01a618cc3ac82e3000628a479a851d02e209bc074802f01ce29fc7d78d2d12261b840fc8fe10a5216e42b78fbf1ee22bac5db8ef71006303c6f08027065a0dc412e806b0dde130459a8237148e3cf404c870319622acc6128fd9104613b47d9896117da1b147a483090d82133c6e68035066e0be43e68826806b00d43c088b9092900d636080350d82172c12384a70e5d00d607d8133190e27dc4f786670ee9000e5d98bbb04de03a401780e714fe1b842d283cd0b722bac15c8bb70952000c49f805316b208c43e48c2117ee172c11b809907f61eec3878d4b1416025a001c56f1f7e2eec13780e9005e039c53f8faf1ee22edc6a382a51c36122c7718e5b0976034c06f85030c661d641718ef7181e2ecc41781f91a5a244c15c89231bc204fc198846d0a523bac7178e3906e2130404686ef148e1c0c3708fe1079a16e45758f351e7a32c45598c251fb2208c2768fb312c22fb43628f490612373432f845d00ca00d436089691812125c24d8669101609d40538247190e000c27d812a806b13f406a87ab1036250c60f849d1966006465e829f01fe134a017c02f02b22eca017c4bd1c5e2eec06f85b9079a16a4294804b145228c4251807f04de34b425e85b9079a16a42e885dd057204944c782c708aa0c7c03e843d0e8e06742e88b7f176e12a41f58aa91936045c3c681bb0372132c01a82a105e61064547802f154207ac3f5407f9f5e2ecc6a382a51c36122c7718e5b0976034c28186330eb20b8c5148f350a3a28c45dd826f01ce34b471c8b7f0ade3efc7b88bb71dee01b44018c0f1fc20d7c408832d19361bbc3c681bb037204a45238de106f61c0c1b884c11e7a32c45598c251fb2208c2768fb312c22fb43628f49196610ac20e8a85183e0a8420780b11a99012e2dc8bbb01be2bac15c804b176601fc5db80fd127e157c5ac823102de2fdc3e48c8b012e2a8411b843f170e0cbc203834e81fb351c1528e1b09163b8c72d84bb01a62eec06f85030c661d641718f350a3a2bac02583cd0b7216a425e8d2d12262ecc03f82cf105e3ebc7178e390ba217745bf85290ade3efc7b88bb71dee303c19686ef148e1c0c0b08fe1034210c40db878117ea3bac6f08eff06e203f479e8cb1156630947ec882309da3ecc4b08bed0d8a3d24184880b129618dc6e68b3d0da106865dd83cd0b7216a42ee85d10572037c25e826f0dc234b40258bb3059e2edc0b08fe10ade3efc7d78f711a8e0a9470d848b1dc6396c25d80d30a0618cc3ac82e31e6a14742948e2f1c723bdc607832d0dde291c3818aeb00fe13f44178de106e2130479e8cb1156630947ec882309da3ecc4b08bed0d8a3d24184841d1b9a197c06a87ab0dfa117432584f5048d05c61b38803176d05861b18625010501fe696891304de1b8425e85b9079a16a42e885dd16fe0d9c4b38969176e126c25486250656121c2a187eb0ae605841e68bb709520cac36186c10d76302412e8aa91aba01fc1f683a682c3206415c88990f1a05c464d87331aba172c1ff80a68107164c1fe404b9a5a09bc25e85b917760f342d485d10bba2dfc06f8aeb057204944c7881f058e28dc03e80830572207c04c85b9024a28dc5dd82c704de1b8469683cd0b5217442ee8b7f097a037c1b38bb70952012c1f586251552326c3f58b65022e1e340dd81b90ab60582041c4550a0a156c27f8509087a2f141388a77127e157c20284a502de198c23d879903421d1c64d8b8701060d3a282c2b9103e02642dc8125146e1b845db84a907d62aa464d81170f1a06ec0d081b902c110f62ad8509087a2f1222ac04b176d058622a8d5881bf330c07280df176e058458d45039252356c6a38e2302122eca27ec0030f761ef40a5809909f7250c14f44f990463ecc27644f389ca139c554828a89df163c26444ed9f7e15bc41c44df94ee355c0b18c0889a70264325445d8eca117222acaff0cbe1eec52787350ec62a3c17987890542210c4c54371827e0c8a170c2e106e1010615c812500820ce422a82ff01120902216c4d3085913661678ac0898f00641438a40823b0474106867088bb1ec4132436b82b21b4c3d6836b08b911fe1e584a910222aa428f445d86da1fcc44843c5878a2aa40c9444782d630ba21ec27108fe103a054c2150152090220fc211131e131c3ae40f582c6016c17f8bb709520cec579865f083e28a42c286e101ce2aa45ce8811088e332c1cd8943087a24cc4de849b01ea163a145c3630a3d066e15c81590335032e04a828b08ba032a02dcbb70b0a016c1b2808a89af023c5e044d182b20d4c02d80e9109d10865db84a909060bfc02d8420898f186c3dd82c9098d133e4d98b1089972ee41e185c712220c7c12240319c360e1c672801919be1852015ca37005600c441a870c898f026440f44c58742242c5e8896918121f8424d8ba483db1f1c0f644c390f212c40728d8b11d50c266ad8ef7091a0c22163c2c70ac2121c2d8441f92ce107a260cef705ba20c407e444397762ee4221851f062e2aa225fcbbb102212a428f80e910e90cfe5dd833f18c912ae32f8367159e302442d82650fc21192253c8bd13c219e2221cbb90b8e025422183c30815128e5148a3116a512765dc83c7012a110c20544919c36124203bc2b900ed124669482de8917034c14b448994e6)) (q (ReplayFast.packedGroup 6 0x14a47a48e5b1a8e0a9415582c51ab624a40c886330eb23b8c5138a291e6a0f843ff8ab30c7638bc00584bb05c63bac17283731f5e3f846a980df020a02a47a88ba91e7a0e1c77b8efe82071b8413740fd800e2ccc59e8b27000603ec45b80fd091e2af43ee40fd95d6096207dc6e104dd03de32f88f501aa03da06cc48705823372067c85916ea2ae442340a98e6a1a9c3b88913054e3524157402397721ab40114091976620bc6a382a51bc20784681862f027d001e0038bb6810b140c3fe8bb2809b24fc57581c914522da449f8aeb0f7e34f40af4007800e000c0298b5f11c1001e5dd8bb9000e2ecc1e684a906c611ec24384f30696189409c81731732152c525812d0b5216b40b04007977602445d9815901b22ee42548b99000e179414082d1010a13340eb8bd91246015c47b80cf058215cc55483331a35001e04880fb1ee2000c5ad88e1000e25a40b8804d1b9a11740aa887c800f2dd4001885901222ecc0ac8b5b0eae2ee41e388ff096a1c64584804d1b9a23d43b780a90f9628c45128801111216e469680990dee10344898007088a09ac33b40fb97660564137404d9dc6000c0488e5b176620bc6a382a51bc207840ac833d027e340c5138ef701d2039c07d856f1f7e2ee406c85291e923cd416286330eb20f843ff829709760b8c28e86ed15660e0c3818e2f1ab62e641e38fe1091a013479e8bed1ea232fc06f84351f5e1c6c53f87430d3216ac2ee8cb3058e290207dcbbb177203640488bb30bc20564586826f176616142f08159078e039c074874b0b520fd432b8aa9022604dc03f83f881ef091c353846481c31b0448987950942200206ccbbb0006038404880d906322eca070c4b509d2302442a40d98122000c5ad8aeb10b22ddc4f289b113662ecc0ba833d0d8203dc370827f01f603840488bb9079a000c5ad89e5136226cc5d98175067a03dc07480e714fe03641b38969159230245da825d05e61d4455440d98d822ddc42c827f0dc22d6c4f289b113661d5c47f87190b162c2407e8a73036a093c54280d9114e070207ec6e117720c0c1698a8f0f1a06a41f58aa881f7078c6968913096606d464340e1812203dc3708003177202445ad89e513662ecc0ba8aeb017e038424b810d1812000c5ad89e5092e19545d9833d0d822ddc42c875715d634b4489879504da202c64387c1115a28d43ea88b081ef2ecc0ba826e81c309746218aa91286195a05fc3cb02ae2aa2054c65f10fa019435083a08123000c04880331765024600187b700061f1c3e2885d16b625f2039c7c712d22b62018c6c5165100ae2948cb0804b14a43774003976e00c45dc8a29127e00ac01285e315d62eec001807307b208245ac88d90f92338c04880a7001213aa053ca29127e2bac3df860702dd02461738bb880e7000c018802b004a04ec5dc8053145224fc5ac81e51402008c04c8aeb00e6259c4b48b4f0572277c4f4881f0f9223bc2e5812b0e5501ce5dc8053145224fc5ac802301322bac0c382b9103d00c65dd802b004a178c6a284e109c634945d94025976e00940018bb9145224fc575802316b2014c04c82b9103e061c00484ea804b2edc0018bbb005600c45d98ba3172e0f342dc8aeb057200945dd802b000600c45d9886700e624240ac86df042a2e8c5cb85b915d62ddc360807915fa01fc05383671022229412d808f053a08e449a80910eb9029e0018bbb079a11c2012c5e1016e12a402d833b1b0e00943a58d8b04b6023c25a829d12d602fc49a805702de0f04150409183fe1cdc3994073976608545d18b97079a16e4575807301c2109c25a83b701221f1c03980e1084e011c02e886715d62ddc24b80a71022096c04783cf053a08e436189350cf6093c0a5894501ed029e039849e8123016c05440318056136c05b402b976e00aa017c2b901f900ae00186df172e0c4c5dc85b917760f3407d81171ab63dc42948f351dc6386c5d98d47054a37840f08e2301a62084417813f092224a43b981d107c200bc7a487ff15663bdc7758eff09161b541718c0f06e63734433890902b20ae42548fe116ea2bac00484eb0a22011c4b184d91582060c1b284fd1c5e0b6c0188f3d1ea2037c7d7812512ee263c61b87430f3a02642e8843d005500be08b800302b6219c5cb80fb176624240ac86df05722eec1898bb9079a2dd45758009043e13ac02380791afa214c0d38d0b096a05a4017878d14d6162c3e388cb00fe25f40538091083e091c49d8102822f2ecc3178bba81fb00243c940fb8272000a07bc8b91051037e2b78fbf184a3f643778961148e0c0427c407f80fe2eca011cbb900a6008a053c735088d025e1c380f7006101f660483ba8007000c0ac8bb280072eec57582b917e201f45dd80031aa602da03ecbb9127e28a40298b5900462f0c1ab81e517ee026440f8237046220540c3859f176e07f460482470b960974095807c80ff076c02b81ce80072eec57582b900062ee449f8a2900a62d645fb802317860d5c04c881f046e061c40a81410b3e168c1b38c09176e05240958c6504ba01f40ac8bb280fb09bc69686e11552244c08087c11629012e07c80fb0266321c25c81ff0cce305449a8437048500f67718f3d1e7e3cd401ac30909be3732017c0f901f600f46434003800605645d940039c362eec06f850305722ecc4918e2f1c72) (ReplayFast.packedGroup 6 0x254c1c38bed013e10ca023c04714522ee429483c30ffe085c55980bf07063efc1ef80cf015232fc5d480a2808f2ecc6f080031cb605645dd833d1dc6351c15281e1027e08ec5138eeb058a00fc3ac8bb71c5e18ec00584bb05c63bdc607846d0126011c45b882f1dfe3f8442c856f1ee202f40018bb31776001c5db802717222bac0ab805b00f6012c32a898914b20182025cbbb1766016c0038157176e000c0ac8027172201843b3804b048502f67df80cf015203dc5d48dcd070e123404f8cb31566051c20d407b9776096c0b1847f177101865dd800702b22bac3ab885916b601841e580bf112101865dc86ad127e08fc0b78a6504160884177821d178e23c4444404b80022aa4448404782b21b8415482b8804f2dd43064007800e2ecc18c4007976e2ecc0ac8e5b1dc618ec6a382a51c5e002c25d8de103c20b1401f875905c6000c42c8bbb16b62bac003802708a22ddc5558f3500be0cf428e8d5b027e20bc49486c10476289c77580fb004a024407f800317762ecc42c802716b62aac4d98159067a1b0402f82bb16ee2bac030804700f61b8407380bd013a1cdc02589ef1006244c4b68181102103fe05b80a900562ea41f8409181f203fc45481bf0ef9009e5dd8bb3000e2bac0ac83c30952009c1b1806d1b1222dc08140279fc2000c5dd8bb3000e14a47a481591cb63b8c31d8d47054a38bc00584bb1bc20784162803f0eb20b8c7b88faf067a356c09f8929047620bc5138eeb01f60b941b980250ffe04045dd8bb3004e001c1e180911006011c1af878b1551040e42c8b5b00ea02a411e41019f7e15bc1ca40fb854a2ecc6f081e1058a00fc3ac8ee31dd60b9471783e106fe3cd46b481bd1b99009e082802680d7120c28f806a815f2eec25483630326120c035c2bb029d009e5db80fb00d6009c2748bb300da02ba035cbb71776001c1e180fb004e14fc29a854115d62d6c036801d032612a437080e700ca11ec24381e304b2172c12f86a7091e1c34079887d059201ac33182af032a2aa44b882d500ce266412240fb8006009c07d8ad116ea183207dc0270a822edc5dd8007078621645ad806d032612a407380650152260a057cb5b05a2248c15682c90dc201ba013c02706322eca037caeb091e186c4c1824718121d9c3bb4027976e01bc5dd8fe100c2000c5ad8aab0576011c07386e11766056419e86c113de05c4401802704ba125c22680ae817b1a9c39a86b9157a30ba03dcaeb12e60722030c003000e2ab479a8e5b1dc618ec6a382a51c5e002c25d8bb31bc20784162803f16b62aac4d9882f1776056419e813f1a060184171851d144e0f840128eeb0d8226c442c89ef00f632b479e802b012202da03dc9291ab6396c6a38d691b9a23d43b78b7b0742074c1fb813d057227ea037cfe100dd01965dd88b700ca10dc6c440658cb622dc03285fa80df01bc18c8bb280df396c7718d47054a2ecc6f081e1058a0a5c25d803f0eb20b8c00180070a523d245dd8159067a04fc11d8a271dd60b941b986ed00f63cd41f087ff016e2edc5dd84a9000e2ecc0ac83c3067602440238171182a1b84073802700de02bc39b851711b224143a7831508c2040205bcfaf1f7e15bc22940af90b22bac5ad80a90139024619d8bbb0952056400383c315d62d6c04886e1057219fa048c8b704b2216435387350d6a22ac24786790592111415788c10f2901ee5d9815910b232dc11881630ece302405480a6809b28a45898163004701f44a9400796b62ee40a786ad145232dc4d6876718120bf42af4003800e2e5c5d983190006008c0368bb68047000c0b38bbb01f62ecc1948bb68007000c0ac8bb28007000c0038b3b0a66008c56788551811008e0018007167a008c026827d0152033c5dd83cd0b6a2bac59d853317221d5c5998b2700f61b84137407b80f628c46238a25012202bc16488f1110a0abc28080e71226217c60a80b70f1a06a44088bb6816f228405e8a92815f1cdc6c88c2f064222340a882ef133e111420485010a61024662383cd048e1d8c49d818b176e299454783eb008e049c3c689d680f71f5c1238763127621b449880af14c901365dd804d01ca0ab416c8bb2809b01340ac8bb2809b000c0038b3b00f614cc0268f351252356c57580231f5e3dc45dd8fe11cb63b8c31d8d47054a38bc00584bb167a03f405b8fbf00c615bc0548381176637840488ba9105e04245138e391dee0b1477582cb12de1b64607837305c23bfc0128387148e3cf4381802b156630947ec882309da3ecc0188cb31ad2373422e83a1029a30242fd8650813b1df4123893b013903f6699880a816f000c5dd80231aa602da03dcbbb00f6039415682d9176501ee03d8159176501ee0018007164e2cf45758bbb01f605c40818a29167614cc01185291e923ebc7b88fe11cb603f403d8003016e008a07ec10501520e045d480fd1b9a26543b7845d126a236c1d0865081fb3cd44948d5b1dc618ec6a382a51c5e002c25d82ab03220b143198a270eb23bac1f082e305ca0dcc3ff8ab301be3d4479e83871dee3bfa07dc003000e2bac5998b3d164e03ec45b80fd05920abc48987dd04b103f600188b7000e2bac593848f04b101ee0018007167614cc59e8b2700f605645d9407b81fa040c6e68995126a0e84054807b029903f60018007167a03f45dd8f710046)))) (q (q (q (ReplayFast.packedGroup 6 0x12a424440a38ffe008204ccbb71776000c04c8bb9000e0d8c5cb87f90012255204ccbb701ae001a040cfb3059a15bc1cb4063977228a44d38063127e2d641ab8aeb0e822abc43789e3181202044d0408596e62d644d3852080eb2ee44d38b590765018e5dc8b590c8101865db84a90bf60d8c3608aff0cbe0cec0f484c914e6012c10084970222118c5c88ad117162d341d1404b92d21602023c5250baa266a010cab317da018a00cc2b9024a135c0254007976e001c18c8bb2800f001c70d8bbb00c202147178e39008e0ae40b38b1f1cb63b8c6a382a5091612ec06986330eb20b8c0018bb31bc20dc416e8eeb05ca0dcc7718e5b05ba3bac5dd82e901ce03a41b181c51f5e059c15c82af05b632942b78f7100ea3bdc2608bb91e6a023479e812f004a00ac5238ab3058600645dc8bbb01ce03a41b1857f16c21e2c1c8824102c20cd41b080ed095216fc23d802d07fe0a1c11c40199f7e30947ec8291068209ec31084ed1f6600c400c8cb3183e15fc5dd836309520f0c3128c3f040a0ee46c681428033008400c8a41098e16fc03ecb350472047c597406180c20c645d9407780620da2030cbbb00c2039403b8bb280c33b8c0038e5b008e000c0058bb3105e386c2818de1027e0f547758e2f06e202f46a382a501a618cc3ac82e5011a01d45dc8f351e7a00ac24584bb05c60dcc0128f7115660e0c15c8bbb02b20abc16d82cf12261b047f0856f0cfe1b842508ef700c2000c003804717660ae45dd867f1dc6396c4178e1b0a06378409f83d51dd638bc1b880bd1a8e0a9406986330eb20b94046848b09760b8c1b98fe10ade3dc403e80a9007d01f65dc8f35017e009479e8faf0056291c55982c305260d0413d86191fb20afc7d9803117762ee41e1833b09522ecc2c28007057219fc07386e102b20abc16d82cf122638bc70d8de106e220bc0238e5b1dc63bdc1848dcd00fa3bdc5dc83c3067612a45d985850dc211a44088137023201fc59a80991e1600841c984c7039e17140c6860a813332cc60f8b2319be050c1fc8737081e0d245398ad680fb00b423d81d5090e29cc3e088af0e6e1cf466f8c1f1966290465e85bf14de032a030cfbf07c63ebc030812501b22f040188b3501320c242678dcd074211742fc8c0916122c0c3028351183e32cc01084c680eb002c51489a716b22b140b1846310d201f2023c04706322eca023c0071c362eec02380851c5e38e472d8ee31a8e0a9424584bb01a618cc3ac82e30572059c58f82e901ce03a41b18f490ade3dc40018bb31bc220bc0e28371027e0f547d78eeb05ca0dcc0498a4701463efc38180f71f7e3ebc5758e2f1ab615bc7b88ee31a8e2d6426f80751b9a07346608309013e051c5598fb3197e13b47ec844081ef2ee479a852907c21ffc5598c251fb20a441a0827b0c4213b47d984c117d9028e5dd82e901ce03a41b181c50572059c15782db194a12a45b0878b05fe11ec051833b06c612a41188aa103d213240dc80b50a4e175404140a3977218940514047808e2eec07280771765011e02383191765011e5d98de1105e38bc72d8ee31a8e0a940038e1b091612ec06985030c661d641718fe11e9215bc7b88003027e0dc41ea8eeb05ca0dcc04980bd013e2acc1c180f71dc6001c72d882f1c36140c09f83d51dd6351c15280d30c661d6417280031c5e0dc405e809f091612ec171837301263dc4559838317760ae433f80e71fc23d242b780fb1cb6351c15280071c36034c28186330eb220bc09f83d51dc63bac172848b09760b8c1b980931c5e0dc415c8bbb02b219fc07380e90dc238e457584a9000615bc7b88b59127e058c5fb804702ae1e3c554881105fe00041888d5d0a16142451b82370e8e02640cc84c5095629da07dcbb917da012c1808faf064d03de7df806117da051c514893f02c603846e6830881c311744de40bd9dc6386c2818e2f1c721302023cfe11dc63ebc26f8a471b9a0c242608147013e3ecc559836e807f269c49f804712d200fa054cb59134e28a415c815702c61fe4461894110d22aa460480010abe195424d40a386c6059c1748b6111f6152c2aa82b9055e0cec2548ca505b6020c2ea8d1a80f72acc031c38300c332fc1ef404b8796055c02d8240808f269c5ac893f08c6259c01fcb591a7a08c440a80a6804f2eec2548c68800f2ecc0038318801726c40314007976e000c005885916b62ddc5a289b313622bac5d9815917760aec00384a9007e011c07480e7004d00fe5dd84a91766000c005885916b62ddc5a289b3136220bc3cd8b9115d61d5c139852908a23cd472d8ee31a8e0a946f081e1058a0a5c25d803f0eb20b8c28e8159067a24a409f8d5b0476289c1f080251dd6017c15d8e2f1ee2001c77b8eff019e02a45d483871e7a00ac5598383008e1b8405f8fbf08b61b146598d691b9a11741d08c09057215ec07082ae808f033c42c8217110a0a9c31881e68017002c18c8bb280172edc5dd8007001602bc07480e71766009e1b181c48017000c72d8007176637840ac8bbb067a356c7718d47054a078409f89290476289c77582c5007e1d645db8e2f0c76002c25d82e31dee303c2368093004e3bfc7f0885909523d242b78f71105e03ec02381591fc221647a48b5b0ade3dc44b48967159e012c0ab807b10aa090a025cfbf019e317405488551752) (ReplayFast.packedGroup 6 0x20441088477027e0c8c16e8ee31dd60b94260808d0012269c79a8f3d0056122c25d82e306e600947b88ab307061614003882f1fc23ebc294808b08be29cc36283091b9a012c22e849680173efc2b78ac500163cd479e802b016e01ec01883091b9a11742fd84a91006147c554801d066626cc24b83a1181217e42b38790803b197c1018213046629540708ab1126619a456183c910e613ba00ccbb9134e2d6411940099a8e0a9470d848b1dc6396c25d80d3176637840f088210eb20b8c00182031c5e388c71c8bbb041a083c408821108ee04fc19182dd1dd60b941b984c1011a0094003882f1fc23dc41198b591e6a3cf40158ab3070600245d98003177608341078811000a08cc5758b911716197c00c865f1766000c5dd820d041e20440028477169a2d742c281590d822e445c584a9067610840fd8803078613246c4802d05320804098899d07f224cc23c84cf095500665a68bbb08ee1b042c28bbb09520cec0458803078613246c48a730032262a004cdcd061200c41b4847f1f5d001e6a382a51c36122c7718e5b0976034c5d98de103c220843ac82e30006080c7178e231c722eec106820f1022084423b813f06460b7477582e506e63dc4109882f0982023401280071f7e15bc5628f351e7a00ac55983830e0600746e6845d0012125c02f8249038a02da004c00304662d340038bb304062eec106820f10220014109800b0d822b1c4398ad115d62e445c58b770cbe11740048aa9095201b419984c901aa192c4c58da9133a240c0b5401d8006084c1088ac51e6a15bc7df8bbb041a083c40884771ee2080c7178e5b1dc60c240188cbf1fb20a441a0827b0c4213b47d983c51f5d001e6a382a51c36122c7718e5b0976034c5d98de103c220843ac82e30006080c7178e231c722eec106820f1022084423b813f06460b7477582e506e613040468025105e3dc408a8faf007e00f45238f3500562acc00e805f00422ecc22e89b1000d00866e6830900ed00765dd81151f5e3dc40018211040600fc79a8e5b1c5e08341078811000a11dc5d9882f1dc624a470d8d471bc204fc6ad8323054a07847118e39098200f4568801d1b9a0c2401880d310421d6416e8eeb05ca02340158ab31f660b3422c848b09760b8c1b98025148e115c148834104f618841198b4d1dee15fc0b98b911716084c004829901d22d84554813103be0e4407682d7028615bc7ea87210e360ddc3808d551206202a00ec23316ba08445dd8115007e064c5d9857f02e60834107881118220a640748b61045e2aa409881df07222144076818f128609145588095146208d4034840c801300245dd401984022672004c4a90515001e0368060800b2edc001821316322ee45758bbb1766130c0028003042608445bb8b41000e117421c40079a8e0a9470d848b1dc6396c25d80d3176637840f088210eb20b8c00182130406084458c8f350a3a2ee47178e231c7204fc19182dd07c200947758b771682017c7b88dcd105e12346568f3d00562acc1c18309006200247df821116ee084c5a0805f01023ebc58c8bb917762ecc1e5805b101d00160018bbb041e351c1528e1b09163b8c72d84bb01a62ecc6f081e110421d6417182130406084458c8f350a3a2ddc5a089b300be26c43cd8bb91ee238bc7118e3910f604fc19182dd07c200142608f3d000e3dc400182130406084458c8f351dc6396c6a382a51c36034c5d98de103c220843ac8e2f1c4638e45dd887b027e0c8c16e83e117722ddc106820f1022130479e802b1566122c25d82e30a3a00945a0805f105e04547d78a47010200c41848dcd16ee2d044d989b100322ddc5a089b313622eec565845d0486030c2c04019889e117460440079f7e15bc1a38faf14ae0f9c1328abe800b351c1528e1b09163b8c72d84bb01a62ecc6f081e110421d6417180030426080c1088b191e6a14745dc8e2f1c4638e45dd887b027e0c8c16e83e1004a3bac5bb8b411366017c4d88f7107423734417848d195a3cf40158ab307060014018808100123ebc1b58fbe800b000c1018e2f1cb63b8c1844003800e001400180331765000e0018007000a2e5c3db87c50f8e05f2002c005176d00262b7807a800b2ecc003800500120b6415c8159056500160018007172e00a40018007013200143b989291a8e356c0e88ee31dd60a9470d80d3176637840f088211c4604fc417849105ca122c36a82e306e6024c00e8e2f1b9a3d247b885290042001c0048003013200145dd87731252351c6ad81d11dc63bac1528e1b01a62ecc6f081e11042388c09f882f09220b9424586d505c60dcc049801d1c5e37342548f491ee22bac5cb8fe100323ebc5238ef71dfe025c04f8ab301022fb45ac804d1b160eda014c0e3177100867718eeb172e3f847df856f01c63bdc79a8eff05c2025c051401d9dc63bac5d98159172e0ae402e8f491ee22eec00e859900422e8c05288f7048900862948b971fc23efc2b780e300523bdc79a82791dfe0bec1bd87ff004101760718bb880430e1c01040058006001c4338bb3177602645cb8aeb00e60de40bb892f02fa018c3cd8d17053a06241db858b114a0014258805d05b21e24059878d0c92293425b852a800b219c5cb8b771b2a2ecc48482b902b20014054816500f21e3403f828900f902a605586a2800b242436f8005190e)) (q (ReplayFast.packedGroup 6 0x28c4077808d00361ffc0408ab319d633647b88bb3105e351c6f0806d054a0b146e6824b007a0a5c72d8759069a334c5fa824d1776000c03080010c7a33c402586fb01ce13442b7830100ba0d0413d8065197e3efc19c86d3048102367998bb3105e351c6f0806d054a0b146e6824b007a0a5c72d8759069a334c5fa824d00c233c40258bb916be1ab47d78a47011a396c6a3806d105e37341258cd317ea00041ce8cef127e2bac1c48266811b33ac7a8829b156601fc4b08f5f0bb602e44dc89570119020672d8d471bc201b45d9882f1b9a092c6698bf500020e7467782b90e91006e00085630102006c4e0408d96160c6a03fcfaf0ade01fa045cbbb176e00041a9808907b201ac51884a91b122ee43568b5f00a6033c1d281f10b962614182408997660c6203eccbf0e2615bc03e4083844608941424081989e325439b81210e1901ee3ff870315660174612807a80ff0b0c1d5807d80ba01ee03283b480d701ac5dd407997721ab4500858d11de172c4f089eb035d01ae1a987a480b720ac7ea871300d6016a02fc0190731016e02f805b0649018e031806b00b60d0402f856f1fa901de5c5877880d33f5403440738216094c77682f480df0f6c107808880db0a940f08bb280d73f6c20040699fb61882033cfd9052101967ec840080c73ed47e140619dda0b9202fcfe1122901767f0829280b73f8434e405183620ac2026c2eb0561012e28e82b0808f06c4377404585d61bba01fc1910c6500f66818632806f07d417640358d2a2eda018c323176500b62178bba805307cc2ae844a804b0c1c5dc402380a62d645cb89f88043057401c8bd2803b155c26e888680172c1400540079c362ecc6a382a51bc20784711813f000d00660848bb280170d5447e4005851e03c2001cbb3105e37846e68e5b06321a42000cbb70002080c0014001800608440018213000a000400c8b5f18ba2dd45af893f15d6002c3b3878710aa29945678a9f120e029a00cc00108920012005ca29135a008a000c0010016357c001400b800200145d984250065000600182110006080c0018bbb00020d941af880e800300140008b5b1556002c001820f041a0014115822d17762ee415d8b771766056410984a913e6200c286806505322aa45088317081610fc18a841302fd00065dd800300020d941af880e800312a45d9815900162ee400180011826086c28f8aa91422019c18a825500310006005880309522ee41e18005176605640018213045a089c114822b041a147c2218299155200045088317019e13c4205843f062a1e344ea84030041006612b8b1480172eec001800b06ca0d7c407400b8016080c001400b9776002c0028b5b15560aec00c84a91b1100665dd800516b6000c1098aeb16ee1b0404888030d8200145ad8aab09d22bac45b806f189a0e0439a88ab13ba19e2005c00304062eec2548bb90786000c0058d8906ca0d7c407400b9776000c005836506be203a005cf711f5e2ee42948f491e6a396c7718d47054a2ecc6f081e1058a0a5c25d83a90eb20b8c28e80051c5e2eec25483c3105e002c5758fe1000618940358477100611ec022813f090e01946818a271dd60f8400c8ab307021a9c45587350d6a21f407986791b9a198c222848d19823cf47a880df11b2179c2ea8b650452066a005c01d00150086579800511ea197c23286a103cd007610880028017002c5dd40199e9214a43ff400b97660d8c002815915d6000c107820d040608ac1168b5b1772084c62e8b75019e0aec3068ad1015e12a442d84bf05322aa4032809d082610fc187840a801337845d98370800f0f544174005800a2eec00182a3041a083c0c28825176d00160028e5b1a8e0a9470d80d3176637840f088210eb2000c1018e2f1c4638e41068bbb041e2edc408833f06e20b74771848b09760b8c77b8c0f08da024c77584c1013e200c1088f711e9220bc0038fe10032001c7f08bb3105e05647718e5b1a8e0a9470d80d31bc2078441087591dee303c0028003040638bc7118e39041a2eec1078bb710220cfc1b882dd1dd6130404f848b09760b8c23684a91ee23d2419d805b0b0a0e6c016802705fe0a6423d8131016a32540058bb91e66002479e8dcd1ea20c241e940199f7e15bc03d814717da0c2449f816301c23732005cbb302b21614098848707f22c342f380468013000c10680f509bd001e5d9882f1dc6396c6a382a51c36034c6f081e110421d6477b8c0f000a000c1018e2f1c4638e41068bbb041e2edc408833f06e20b7477584c1013e122c25d82e308da024c7b88ab3070612a41088f490426001c5d98bb70afe05645dd84a9041a083c4088c110676016c1cd802d101e009c17f8b0506c20a64117847b016203340988555016a09146c385d501062d9414182f7006e0142003cfbf0ade09dc381848301d20f9c7d78c251fb20a441a0827b0c4213b47d98147006a2fb2002c003000a2edc107820d054608445dd8811172e24bc254850c800b2edc0018019000a000c108820d1776083c4088f711a8e0a9470d848b1dc6396c25d80d3176637840f088210eb20b8c1018e2f1c4638e41098477027e1b0419182dd1dd60b941b980071fc220bc260808d004a002c0018bbb041a083c23f8e5b1a8e0a9470d80d3176637840f088210eb2000c1018e2f1c4638e45dd820d041e) (ReplayFast.packedGroup 6 0x2eca004c009176e00045d98029000a036c5928bb880132edc0008b25000a2ecc0ae8bb70afe00042ab8355177634442688009004613540d540098002007c5db8bb317723dc47a48ef71e66396c6a382a51ab624a400c82c5005206b470d88210eb200142bf83550ff62eec0438143004a38bc3ef8bf5032e18f425484d1003a002460f8ced19d63d4414d8ab300e21b6469f80511f7e1174576816316b215bc7d78d3b148e1c0c6128067068209ec1f78fd5105625847ae856d0cbe28a40e18c0913261f841d88ca7099210546c44029805200045928bb6805324a46ad8d47054a00641628dcd007e07640028bb7176615fc00083550ff6007c5dc8bbb010e050c1a1802906322e5c18940299c5e017c4b7834d01363dc42b78f330aae18f477b8f49068a396c2de84d117ea3254122801d032e339c3ff806f1f7e2acc0e283831f5e1c0c6128067068209ec1f78fd5105625847a88ceb19da000a012c02f0631007600280010aae05cc00e822f1121008e002842d0001007e5dd800500022ecc5db806d04d2039c074859507120d2a002c00500022eec1a98bb6800b00140008b25176d00165dc8001000a2ecc00f8bb7177612a4016401b972e0c4a002c005176e0cfc5d94005804600145db8bbb176612a40164005800200145dc8b25176d001600d8029004a0ae40028fbf00022b141098bb71766056415781591776134419d84a903aa13240d28d050c260bfc0354029976e00040148bbb003600147df89a716b200cc5d94029964a2ee200dc01b00022eec5db8b2509522ee40168bb28037351c152801b1c36034c6ad8929003220842458dcd038e0d0c5d9882f05be0d345dd8bb70952000431e8f7100863d240028fbf164a2ee479983451cb60c640e88e2f049a00c477b8029009e065c673894d0ffe307c5598ced070633ac7a8896100fe1b4c020404397760004021805317722c945db4043800a3efc0008bb7164a2ee45ac8bb300670854000856507b21784628871f04220ae45518159059e0b6c33f8d190b520d642d7894318e203442b8855d03ba016433e8a5d06ea26ba002c00500472edc5dc8b25000100160028bb7177612a40168bb2800b00140118001164a2eda012c6c112121b7c0ad813502462e5c43384a1136626c45a681ed00aa1c92011cd47054a006c70d80d31ab624a400c88211772008c1a28e5b0eb2122c1788dcd03a209345ac89a714022eec7b886391e6600045d98de1000620bc18c80611c5e2edc77b80870c7a0bec6768d4d008e33ac01a8cb10d8a2acc4b0838300f9008e0198bb917760f64360800100462d644d38b3d14022edc254806b1b1228c45d981cb02b21c7c07e8913004a321c20b81330cce1e1c4f089da8067351c152801b1c36034c6ad8929003220845dc80231cb61d6424582f11b9a07441268b591ee22eec5be89a7140200045db863d0c723ccc77b8d3f032e011c5d98de1000601cc4178319010e33b47d78e2f1a9a33ac523803519621b14559805a800b2edc0028b25000100165dc8bbb176e12a40028bb3005b11740b1800118122b341d884c905e60efc1d082430c02160453984f6800b00047a48005176e18f46a382a50036386c0698d5b125200644108bb9068a396c3ac848b05e23dc45dd8f331b9a0ae41a181d1049a3bdc0cb804b17660c640148087005a38bc3ff874900622acc021838300fa050c4b08c1f0b0500b60ac82b91ee215bc0008faf020e0192002c00500022c945db4029895200047ae8f5f105a270464a8a1f071a013c20880f900ae0bcc27b80ac800b2ee40298b5918a22dd40008bb7177612a41ec848308f6362407480e7146200145768b9d1766021c039892100522e4465388f30e6e196403b845d15da058c3f087db0bea1b1c2808667006500a65dc805c800b2eec0008bb900a6006c5ac8c5107b22edc254847b090203047b88d47054a386c0698d5b125200644108e5b0eb2122c17882111e6618f47a4856f1b9a0ae40e8824d1dee065c0258bb3105e0c640ac871f173238bc16d80291bc21ffc0028ab31ea20e0c4b08703197e018c38d8699006a00b40ee8c3e80e72eec00083d9095211ec240848301ce03a40608211050a2a8c6648a7f02da04742ee85d1194a1e342ac8c71075a15cc2648a1305e6068c4d78a8e80bb006c00082b902b2017414281250ac6086430b405d80ee117457681631242196439b8ca711e61f3c3f087db1afe2b742fa86c716121404087803380ba081c3394005905e356c6a389291b9a386c0008ceb000a01ca016c389070a0df41c58cf9036619f200dc01b005a1094019406d97760f64035402d803600040168bb68067006c0198bb280b730944b0805a80cb291c03d405d8e6e199c4b6401b8002006c5928bb680b73ebc2b7805a809b2eec1ae8afa808b0e7421d403d808a2f24026401b9772006c5568bb900362ecc5db8a8117222e2c5dd8bb9134e2d7c5b9800109a20d4c35685b307b212a4288806b1b12039c518860301de27fc50189e70c4e2c0c01e89570eda01e201ec2850106055c3d081a88037006c3838bb8803718ec7a48f711776351c1528de100da0b145d98bb90d5a3ccc72d80011b9a20bc0ac824b007a1d640448e2f19a62fd40458b5f08922e445c58c5d057612b400180cf00c22edc31e8353095201ac4aa8cf11b12))) (q (q (ReplayFast.packedGroup 5 0x2edc0118bbb00020d6c2548482804700145dd803b176e00041eb802302ce22442688bb2807700545db800100762c945dc4015802a2eea015c03d0091007e00f802b1771012679a8bb90a520512022cbb7075e33ca01fc005117e2eea017cbb9005e2eda010c021063100e601f803900cd00be0178004800f00b4003402980522eda012c82100e20c2a011c3d707860f645ba8bb901d6119c237804908d60aec554800f0046009415d83d9004601140248135008500960008009004a108c2e4894f16b211d45aa8b91158e2b445db826308c62ecc2bf866f052a0b4c0058a9280470374002401d805a2ee401d8e5b000e3ccc0118003003a193c03a404784c6126a01fc03f068101161098276808705ec0f74041805a386c6a382a501a500fe01c827a807702140044039802a2eea01bc6c503ed00ce5d9803300a6320c0914033934e00245dd80dd057622fc495820d07d22eda018cbb3105d00965dc8b591401006e0cf81a5055d005600a80dd09d600c4012801b172e2d6425a88d516ea0f72018c01509322eca012c015177203744e98bb6803b2bb43b5401b802a0f644268bb6802b2ecc01880090002007400a89b104c626ec5dc8943090a094200ac01d01ce096c00a801300122dcc002817304221b041538037003a00540098bb71a4a1b7400e80e7042200140b982a700121b041f28b73000200b42bf802514e6199c019838f0236286464e824f0eba168400d8239011e2ee201bc49b04861e1c44c8d248067007407383e5042200140b982a70dba0094086800502e60074073849300020a3436e83e5002a004c1ad80310c9e00cc5ac8b310efe12ba019c47d177100960048001063a18a200ec00500022edc00e82490b2a20ca00ecbb700662ee40b180310012098c01286c116e60014108849b04861e1c44c8913003900ce0048001090a0f34108800506b6013423d859508522882012cbb7000a0092018c3d9176600c401980c9018e031400487eb006e00e438f4037806200cc06280c701921fac01b8ac080632edc00280010a9200dc1b3856b0f4e00c42728aa904d20012019cbb3007600dc0198bb9000a00041b3803f09ca139c5548041056a0af44bd88e8807f00140008bb7106500ee002803b09ca139c554803f176d0106002821109ca139c554801b055100fe1348004807708441304037800a05cc5d9403380022c945db403182f2003c0098c80805f2eec06e802f185218aa017cbbb01ba00ec5dd402d976e00b41398008805b2c94000402999da0fcc65a8036804733b40228cb519d5007e65883bd056d007615c8167061a188a004cbb7001200040028355067e) (ReplayFast.packedGroup 3 0x8c05d8d5b003220843ac802500623bdc000835b1ee215bc0048bb31bc2001c0b9857f1a7e2f847d7800317762ecc5db84a9008d000e6e680030aae0ae4005802119da00a47df8e2f0056291c3818045134e2d645078ac504662b1c5698ad102a6098c48982db08c634dc25c889300363ccc00e8035003e198401b8038808b00045928bb88073309441580690071006e5db8001164625341c6828f000a05cc5dd8ca50afe0d6c23d804508220e7c4bd814300360282023c015000a2eec0b98bb715da00041ad803d01d2039c2bf8be101d6008c004847b112628c45dc8a0f158a2e744908ad315a2193c023403d800a)) (q (ReplayFast.packedGroup 2 0xd8c06e800b0012009a005c00f001a00440058b59000e2dd4001400f800200441b6800f08e62ee2005c0010426219c02140098002004c00b820d0085001e5dd800700662ee2003cbb7000203741e84005802a04d2001c0151689000600a8bbb007600f407480e701d6396c0168e1b008224a46a38005176e) (ReplayFast.packedGroup 1 0x5dd8001005e2dd4003800516b2000a002c8670426000401f8bb280032edc00380050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400600000804000a000000004000000008000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400600000804000a000000004000000008000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400600000804000a000000004000000008000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 122, 157, 159, 174, 183, 205, 206, 218, 226, 229, 231, 235, 243] 0x808a40400600000804000a000000004000000008000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
