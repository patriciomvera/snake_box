import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021f43d86d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x340580a012223846010) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622bc48831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623445883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e470881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2781f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xe616c29843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61b43582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45a839)) (.fork (leaf 0xc21742681d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744a815) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439855) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc53827) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1762dc59833)) (.fork (leaf 0xb215c2a819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1021c436869) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1141d9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15e2ac4782f)) (.fork (leaf 0xe615429813) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2022043f861) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c632c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11b806))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15224444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc598a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce18c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c6589b)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b44682d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1de2fc588af)) (.fork (leaf 0xb615429843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b853) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x13a2444688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1a433827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45282d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1a616c2b853) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043c871) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61b435863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a81d) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa25449815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c6584f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x103145) (leaf 0x79072)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1642a815) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x16e29c4b837)) (.fork (leaf 0xf61742d81b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61dc39853) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x1622bc5388f)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21c434867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x16625449883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1541a815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622b454831)) (.fork (leaf 0x1ae1642b853) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d6394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x20238460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45d89d)) (.fork (leaf 0x10aa13) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xea15429845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d454839)) (.fork (leaf 0xba1542681d) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642b849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c434831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1622b44682d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de2bc5388f)) (.fork (leaf 0xe616c2b853) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043e879) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ca334628c3)) (.fork (leaf 0x104169) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b839)) (.fork (leaf 0xc21742d81d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61ac33863) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744d895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x1de2c45782f)) (.fork (leaf 0xb615429813) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0x1d21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2581b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x114a27)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822c4578ad)) (.fork (leaf 0xea1742c855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10813f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d42a835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b21642b849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c234448851)) (.fork (leaf 0xf61d439863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1822844f821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xe615c29813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10d1f7)) (.fork (leaf 0x17a2744681d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2681d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1762dc59893)) (.fork (leaf 0xb215c2a849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2444788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0x108a0f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x133836))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b61742d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x16228448889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744a88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x1622bc5588f)) (.fork (leaf 0xae15429843) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021f43a86d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21a433829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e22c457831)) (.fork (leaf 0xb215c29817) (leaf 0x11a804))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d633c6588b)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c470881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1131c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1742a84d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2644b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f899) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x101163) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de2fc578a7)) (.fork (leaf 0xb615c29843) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043f841) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x102169) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b2354698c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5d03a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xb215422815) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be2844f897) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722dc59897)) (.fork (leaf 0x1b21642b819) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x14227448821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc3583b) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x1de2c45788f)) (.fork (leaf 0xe616c2a853) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21e434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a62cc49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16e2d4598a3)) (.fork (leaf 0xae14c23817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa15429815) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0xf61ac3184b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10613f) (leaf 0x10ea1b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc217c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d459835)) (.fork (leaf 0xf21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45288d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c861) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61b435863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a2744680d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x10c145) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45582d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822c457891)) (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f81f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644a889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39857) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a224446889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10117b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xae15429813) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1622b448831)) (.fork (leaf 0xb215c23817) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842f851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3ac678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa15429845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742681d) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c428831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c440871)) (.fork (leaf 0x1da2c45682d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de2bc5382f)) (.fork (leaf 0xb615c29813) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x102145) (leaf 0x73066)) (.fork (leaf 0x14227c4e899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45689d)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19226444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1be2844f88f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61742d853) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x14224446889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae35469853)) (.fork (leaf 0xf61dc39863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x15629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2744d895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de2bc5588f)) (.fork (leaf 0xe615429843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043f879) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2644a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346584d)) (.fork (leaf 0x1de1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x106a0b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1742c855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x13224444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4d897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d42a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde19c31827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744681d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f22e45b839)) (.fork (leaf 0xfa1742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e2444788b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12c828))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1622b45288d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e22c457891)) (.fork (leaf 0x1aa15422815) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846e8a1)) (.fork (leaf 0x15623445883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2d853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1a22c448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2844e895) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f5c1144235899e164a119cbd70b3508b64428b5082a305447f0422982a23f7a113c6cf0e4d089647c88f31202081c5a842238b3a2edc2c942218e9e2fc43a8421f8f822a8210ec6c90d19086e2d482198462166210bc5a90b310856416883116c9084e118859e82a33f6c0a88fdc842321a44338136841f1d245ff874a841b2194431813684171f045504207848a0b72102c8e304720b7a101cb4f0fea30343f94201961a2c4c5b241ff824a04ea0fec91b15f629aa0fdc99110ca1b5434641f987ba2f2c1ec41f78f2e2d520f9c38d070e04d20f8c17d09e907be0a1878b0f7a1e0a0f6c46108ba04e20f5c5bf0b2507964e381e483d328345028b6483cf04844d481e5939604ea0f1c12d025e04e20f0c5c10b25077e2c981dd883a106c09a41db96a20a445d2828c8243269409089a883b325bc4fe41d787c60fa409c41d59ffa40320c4c1891cad074e0c48e5483a3062472941cf831239420e6c1891c9d055e0ab8d6a8397055c6b441c982ae359a0e3c1571ac907160ab8d6282cf059c6ae41bf82ce356a0dec1671ab106e60b38d56836b059c6aa416982d234fa0d9c1691a7906c60b48d3a835f05a469c41ad82d234da0d5c00b1a5d06a60c08cdc834f060466d41a5830233620d1c18119ad06860638cba82d705ac655419f82d632a20b6c16d1939060e0b68c9a82c332340c1816118fd06760c18c7a83372d1c1aa405d969601720ccc91d16a9065e61389fc832b209c5fa882483271b9c46041918a96063e1b783d4831b001c46988a11215062e3b3876916c9062672580011c99061e5278a51026d05fe5a787fb17de1fe20bbccb30d4232d2057c6b3015e2d420b4cd33028634d20b3cd511aa6058e3d08b5102fe2d5a0aecd6d1ade05663dc8b4e82af357c0a58d608217348468f8b9919ed03260858d0a8017002c68d8d0b02aa002c0b281811a3603246668cdd19de002c0c080c71a36032468e8d031a0a33dc6758cdb030e332a0aacce1172a338a064cd0b19862e2c662400b831203240c08cdf02ca33440bb8cc102d632c40ac815702ba058c0b381550016402c8048c408017002c627415582aa31720b3c16718cd058e0b18c7482bb0574642415782ae32520acc169194503260c08165018e05ac0b68cf319ea338c66e8ccd199e331465e8cab193a062c0b0815918fa31fc63c8c6d019231aa0c5cc8d0e7a32220c4c18102ca031c6838d0919ee06146778cdd199e061e65d8cb3170632d20c2ccf719c22e446714183830631a409e8c6a83070564636418199a6051466a4165818e05dc65f40c78302060c0b2816102b2323c6488c8918fa31fc63c8c6d018e31aa0c1c16d193d06060b58cac82ef05dc0b68169194105de0b58cae82db325c0018c9882d7329409f8ca682d3055c0b28c9282af05740ab8c8282bb058c0ae8c7282c7059c0b18c6482cf059c0b49009200e30fa0b4c00b1899059e0aa8c5a82cb055c0b08c8082af05740ab8c7082bb058c0ae8c6282c7058c0b29007200a30f20b2c00b1895058e0aa8c5882c3055c0ac8c6e82af05740ab8c6082bb05740b09005200630ea0b0c00b189105760aa8c5682b3055c62f815902ba40047ff8c3682bb002c622415982aa314a0abc15702b2400c8008c3882b3002c623415798aa05565a58c5080172d1c621400980122fb4005415380122fac005415180122fa4005414f80122f9c005414d80122f7c005400780122f140054005800a2dd4003414b800a2dcc0034145800a2dc40034003800a2dbc003400180022db4001414380022dac001413f80022da4001413d80022d9c001413b969a2d245b0413996962d1c5af413796922d345ae4135968e2d2c5ad4129963e002a093cacf001504964968006824724ac00341219252001a08ec90d0005046e3d68006822f1ea400341158f46001a088c7810005043e3bc8002821b1b1400341078d86001a082c6c1000d040e35f800682031af400340ff8d76001a07ec6b9000d03ee35b800681f31ad400340f78d16000a078c685000503a633e800681cb19ec00340e18cf2001a06ec677000d0366338800681a7191400140cf8c82000a064c63d0005031e31d8002818b001c31b80048187001c31a80048183001c3198004817f001c3188004817b001c31780048177000c31680008173000c3148000816f000c3138000816b000c31280008167000c311800081630024310800a814f002430f800a813b002430b800a81370024309800a8133181c00440938c020022046c5d1001102261c18004810f0e04002408186fe001203fc37d000901f61b9800480f70d1c00040778682000203ac19d000901ce0cd800480e3065c002406f832a0012036c191000901ae0c7800480d30634002406783160012032c1530001018e0a8800080bf053c000405982960002029c0c90009012e063800480930314002404781860012022c0bf0009010605e8004807f02ec002403b8172001201ac0b7000900ce0408000806301fc000402f80fa0002016c06d000900ae0348004805300cc0004027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x399c0e441c79cca071a0dece6303790c8e72f81b8860b073419183271cba0c147364327864e39ea191c3231d1106267168188835f38ac0d741a39c52068a194ce25033d07361e381cd0652388c19f8e3286530ca472043c79c1a0f166fb83c39bc20f066e583bf9b760ef66d281c59b2206d60ae8d7e835b34940c1415d863a05740e281b51a8a348c0d6415d82ba35c218ecd0d060f339467c417798f205da0eacc7702ed06a60ea81a9060e3fca0d4c1a91ff507560ea831d060e3fc218ec1a91ff1053e0a78fb3063a3ea20a7c14f1f790cae1958fb1063a3e9a195c14f1f750c0e1818faf063a3e92181c14f1f71074e0e983211e91074e1238f5483a307441908f4683a3091c7a941cf839e0c847a141cf848e3d3a0e4c1c9039e0c1473a41cf864e3a0a0e4c3231d21071e0e381c9060a39ca0e4c3271d01071e1918e8e837b06f40e383051ce1071e1938e7e837b0c8c74641b9837206f41828e6e837b0c9c73e41b986463a2a0c4c18903720cfc71d41b9865239220d7c1d3035e0cfc71c41af8652391a0d1c1d103460cfc71b41a3865239120cfc1cf033e0cfc71a419f8652390a0cec19d039203546a481bc833b05746ba41838306071c0dc81af1a8d060e0ae8d7282ef068c1818177033e060c0ce832a86773cd45088f3284ef09dc5a841df8b7a077a16acf0b1e1a0b5419d43b5827e1a4434643b3827e1a643464083827e022c041433596ae16f419a43018ab22a82000c00106010bf65a7882f05f90ec65a78aaf0f2e1fea1d7cb5715920dbc27f4255828609521d6c13f0156020a117c13f045d056e0a181b702f2056a10ec13f043907ee09f81fa846f107c0f0408f81c604fc0548407046e023a1d5c457171211421d4c72717f21cb21d2c2df17560b8a1d1c59b17b6165a1d0c59d177a165a065c14501950e7e27a8b56800f001c485439d8ffa2d3a1cdca6d16a90e660a286c6869700041a5439780061a020a6c14d14810e560a1815a872705342664391827e020a01bc13d006d0e160028384871f13dc5ab438389fe2d5a1c0c4fd16ad0dfe27d8b5680f3000c03c437d82861e0a145c28b16a10a361468b5085130a245a84339800e0ce2147c28f16a10dee5388b5486f31fe45a743778ff62d3a1bac7f5169d0dce5398b5482a7054c59a400980122cf21aaca6916a906c609f868c834b0024305416d8a02141c5b140d5836203546948d1f0ebe34820aacce10dd6338a06ac355034a342c0aa81a51a160d5406a816d19fa33940d1830302ee067c0c1832b033a31dc5bc8c7882ab33dc67d815502d9035667080d519c50ba6115831705d10dc650786db032d0d861cd83a102690d7e5ab85c716ae05f40b3435d9b4220cc6d141fd83fa2d521adc9d113b22d92195c32b191506960d28d1286130c247e8435986123f3a1aac1a51a2905de0bb8cb686070c0c663434f9f563eb42ac8b56869315542a38b62868f3aec1f58ebc868b37cc4488df486873c2c4e68f0c823b04744d2434191e61984413433f9c62069c717433d9c02380c6f98df51bce2f046ef433b93a62d9219bc54f16ad0cd61b784fe86670ef45bb83b886632d442e380a5050d0cbe55782f8865b05ec4778b5086370e2425b82c4858707a44fe41f796a20a5414741ab8f7a1f1409b41a7863623f45a841a1849e093409a418582ae09820c0c66b0cda0f6a0b4c4f916ad059e2ab82c282cb1f443e4813682af07dc5a740c992fa25e409b40c79d760fdc75e400b865a0cbc0ab816702d6353c0b481a70342002c0638165030234bc68f8d3119c206140648ce31a421bc465a40c99976333c0648ce31a421cbc66240c999ba332c66d8cf11a06032468b41a1834233ac0d5810b19fd069e0d5810b034e340c68c800b1a610cbe0ae8d78865b362c6bd41b382ba35da0b5c1b3065a069468c816b034e3412196cd2d034a344c6858d2b1a422e6c68f41a582d6340467f818502db0584673416b82c206846764161834a0cb4197816b02da0cac0b0432f82ee32e2196c30319910cae644866d190d0ca671e80071c7d0c9e73b80051cf10c8e742894886433cfc25f8f40863b2d3c5aa8fa1157a3e8a184cfcd0b563f2a183cfed02a63fba0d4cff500123fda0d3c1a119e206a41818165199906860d3830702ee0682183c30319950c167358b5706e239a2143c28716a10ae66f982b91be90c0e66180af1989023e047808285eb387c17a8e2086030da41cd834a85fb19543fe42f9954230a217bcf850a0a3e1a179cb5514de308c53842ef81fa041c3a54115903a045441042eb96a2171c13c8b5104ee029409c427996a205d413c42d59e16276c786429185222d42169c035007e09b2167c053008e09b2163c6e711e61d22162c1d70272013c0fc42c386de13d2154ca45148e04da153c7f7169d0a9625e82a380aa0f52150c74d04fa0a7e3ac813a850b05ec143422f845e020a141c0d701b604d2140c4bf07bd09fe4d48c23135509f63a680fb0e9109ee5358b5484f30a5c1474277850e0a340358275853204e2134caaf16a9099e4eb89dd027509960eb83dc84c309b45c0827084271704109425d9b4e36f212dcdf3053a37d212ac78d0f05053e7da814f1f6d094e5dc82de840f0c5410342519e16118c786420591960812125c4050b2d092676f8ef2848f3d2c0a68f4c8453)) (q (ReplayFast.packedGroup 6 0xfd61fa8b628ac3069c4778b51015a0a1a098c131067111ee370847a8abf12f4056844c853f1d5c14f443f8e9a2fec3a8406f84d601bc137416982c605a2201c13102662d8a0afc15f02de0e521b6c40306da10fa27fc089027113ee5a78795155e0dd2238c8f308e1131e0a5813a8857131c4d3434f83aa13ea184c34f06110cee19d842a839f13fc19d81ce86070d3c18142478676091a1f7c1d507dd0c8e24a8322837b12540de43bd83aa05dc1de8e14838f12540e34409892a10220b5c1d502d505760bb81d502b903560ea80d4837305dc24a81d503723bea0cfc17703aa12540cf435783aa05dc1ab455d82ee07541de8e0e838b07540bb81c4836b07540bb81b4835b07540bb81ac821707540bb810a863b07540bb831d1bd10fde00583f688770d3c21d414f869e053a195c34f06550c861a78320885f13fc217442d89fe10b20e8c33b03a1074e19d8f3103a5156e27f8f5c8aa313fc7af453f82f60e520ddc8c90a7d06de0db81bb0269153e0be828e8a9307040e181348a8b096c70042fd8182198415042a7969e0bf432a882f054d150e25f8a2d0a830dbc226453f91e61f34460439d969e0e74153cc09054d132650784c88a7b069c4778b510462076a29acdf3056e37d2299c3e900860eea297c30116ad14ae17883a48433170410c45299a421d7c68f452782ae1e54139452591e6209a288c3e10a2204da291cf8f1eea3de2290cf8509da3e1a28fc17703aa06d41ae825c8a3b0f941f38b628a37075c1b283de8a33024414c82728a2b05441e9822909f9143e2878b568a2712fc51783d48a232d5457d8505922e09ea005c1d51af613ec00544ff9eae118c7ac41d59a82055c6a14177969e05dc32d81d489fb3fac0d444fb82d6035227cc6e10d5606c227bc54b0a6d13d65ab836f09e7152c1cf44f193ba268a01cc04d007200da0b3c16716ad13b65408a7f027513ae37086ab0ea513a625f8a2d08ad11761b3845d0755136e1b784b108ad135637086e5026d134e5218aec81b31d3c06c8748899b1d6c3ae8b6489971d5c353875289931a7c4d244c797f226b224dc7570d4e1d3a10ec6ab0439080e5a78abb0f2a080a1a5c13702ca1e6424d409f86d60d2a042c09f01090bbe3b1876116c903e607c82ee898b20ac3ce882687e30fc409c44c38b7e167a260c82b027503e607f80f90e95060e6f988991be905861ae8daa82170584085818289733b1425ace9b1d5d12ce7c28a811f0d12ae78584731e19126e0c3849a87032d5c0b48bcb070112a67b38f788927124c1bc44a39b923742133cdf3113a37d2086cf0b04ce3c3207ec0fd01f226a2080c10d020226a2081c9ad0206269217dc0a101950bb617d82ed16c50bbe17789a8893f0df409b449b826e1e1c1be44999e063c62042c0850721125672c81991cb503861ba80e106ed124e60382a6863f0c7c5b1448d8f621ed409b448b9ba2379a243c6930361121613d811706e5120e3a98bfd0e9912063ab86a90e9d11fe11c847d8b52165223dc6ad036111e650e865908ef1a7c46c872488df232c237447585162e841464471918e11be3d988c08293170411141478292051c5b1446b8b82086a234c10704fd119e3df87bb026d118e26d8b5688bf290c11185bd16ad112e3dd8254888f1a743ab872882470dec091827a888b1a8c1da444396a20a3c5c68290864b0c441928b62887f0d441a5406386da0d2a02fc06300be164a117c4d909ae04d2045c0ab011608ba197c7c1065d10f636f81b087c3292c526813687a33c6478d82511dfe3b8c77543cf96ae171c0bd839e879b3d947bb41cf9eb63cdc0e743cb9e223c8a1e4cee71e010f1e7738efa878b3b0476b419f833e3aaa194ce971d550c8e1948322878737e470743c19bf238521dfcdcd1bc50cfe6e68de8838b07146de415d82ba3662193cd811b310c166c08d92839b07341e78f12839b06e41e68efc837306e41e58ee8837306e41e48ed8837306e419f8ec28373067c1938eac833f0c140cf81b9039a3982182c3051d31067e1df819f078e389a1dfc3bd078a38421dec357078637ea1abc31d0782379218ec31d077e373a18ec1c5077a36fa0e2c1b5038a36a20dac15d036a36520aec1ad02ba360a183cb2b150901862ff8060839717f41ab416182c2072a0c1c1611a1e060c18e8d26835b05840d683071a210c261e88308829f053c1f0443b87a20f8221ccf831f2510de7c08f9288673e0c7c844319f023e42217cf611ee110b67b08f6e88573cbc0e944299e123c7a213cf071e3d10967848f1c88473c1c78e44219dbe3bd220fcee11de9106675b8ecc88273ae4766440d9d723b3a204c1c91d45062670d8188880f38740c443ff9be238121fecdef1c090fee6f88e0687ef37146ec400b801636d20e5cd0f035905860e5816119d1072e6728cfc83533f940d441bf9fc606a20d9cfe51fd106767f18fe881ab03546ce400b81aa002c6cf416b833a361206ac3f70366072c0df80d502d635321fbc19d1b110fbe0ce8d8683533f9c0d441519fb20542184cfc906110f867e3830886b33f141ac43d39f860d620a7cf9f029d0f467ce814e86573e6c19543219f320caa181cf970605074e79e81d283a33cec0e842479e72091c1908f44848f091c7a843cf9df20f3677283cb9daa0f2675f833f9d520c9e1828e948393) (ReplayFast.packedGroup 6 0x131e26381388c471f34479882085bb0c5416e457196ae0dbc19a806d073d0b9611c82f105c9020625f84e900820202200c9870ae100c60178031050d00ce01780330899010622b804108990b3e24b8401092108fe52382ce810708fc20e80a9010515fe1a18ef68947380419e8345094515ae2bf850f027114b62cc852d0b2d10e65a888ef0a4604dc3cf822c87e3096c6fe43378a1e15aa070c0e108720dda063cebb1d7a031c1f840f5904e2094336833707a9018603080f48c4313043ca817e8ad715fc2b5461f96a20c5c146806b050d13ce5ab84f30a96187603683828b031ab43a441e78b02079a0f1c09103c517e64e385f88c370c5c14344f389e62d5a05ac0b501721ec43c6879f07c1178605085e085370a6c14a8b628c331edc5a74617955e184a30acb51052e05d414746138a9614ba308c3df16fa0f6a307c85710b204da2d6c55700b60f52253c4a70b5907c60f88b568a2f17ac28b8aa083e3155c0f8460d96aa2abc5a7442f885e2fbc22345519c42144470f40d58aa203543058d9681ab03546d7460b9b42368c5d88d8e893f3b4c4bf8ed087c30f8424f460981d204ea0f8cb570b7e07c2065c695036101160228047006a032a170cf031efa3c6427d85a084a7094c170460782ca2072302c6cd1181180e23a8f151e2e0d0c77b83c68c030bc414182de8bff2d3c415879106ed17f6475875b0ea517ee04b826a8bf3246421545f7932a09ea217c69d0eae1caa216cdf3056637d2106c945128e0832172c2df17260b921ffcb570b7a118c0b343fb87fe0fec6f98df51bd6377c5e08ddc81ff1c9c07f872486770cec21741d383a610ba0dec1d30859068e0d181bc8aa303546d8442f8aa210ba0e4c5511ed9071e0e3849503923a922f7c1c71d4117b60e38e9e83a33cb40e842f581da0bd22f5c55916ad14464718b4e883f0aa420f434f802a0d3a22fc51116a906ee36681ba88a3118c22f41db96a2171c05281db00a611422f3c4b1097e161a23dc96f0d2e11ea1b8c41506e10bf605f82fc8baf2d5c1b78559073d173e46c8b4e8b6b214c34b843c881f135c20744179f0a3e1c17b85b48487090c07684170759066e0cc819a864f0fbc19341fb8d5e07ea2c3ca0f0d9e27f215dc2bb16a115e64a38945026d15be5aa8afb0245156e477885f08dd14d62678b5689f73cac0e844b78cd6207201bc057006d107e09b81650f3e212c167434f845e027a17ac0ef02690b4e5a7864f09f50b3e3c7837c858317d42cc42bb862e076a12bcb0902a5091e2e78b5483b312dc2484161941e0762073c0e301ce04d2025c33b085900ee5a7893f17b615e40b0897f0076012c2f58a0f13f905860b082bd0bd905862c3856f0af217cc5ed8947128a24d41608e0b068e3a4c7ca82cf0b123f042f3825705e20aec6bd8cf70bde05845ed897f145a283c4fe416189563d8c790897f1da63a9c17a8dc91b6e0d3c2eb8dc31baa338c29481ad02d60c9c0b08dc11ba237b419e8e17035e071c74f8eb31d923b742fb8eef0a6a0fdc1ff81890812106420f8425067610b47e98ef71e063c6479581d10aa23dac169855b048e3c9c78a8eff1dd63b6c7628eaf1d3606f40d18e131bfa379c19f8ddd0a3e0294685829300aa01640ee45f7880a3b8a2f7cbdb0be624d41a38ea71d26161c2b78579128e25141608e0b1b6e179c6bd8ce305e233dc4bf82bb1f2a3f4c79085891f8217dc17a8dc9069e175c6e18dd50a5206b40b5832702c237046e88ded067a385c0d781c71d3e3acc764853507ee0ffc0c48409083225fc7698edd083e3d8c25f8a2d1dee101425584231dc60cec777842d1e063c6479581d10aa23dac169855b048e3c9c78a8eff1dd63b6c7628eaf1d3606f40d18e131bfa379c19f8ddd0a3e02942f745f7941e27f22f7c12b1a15179e2c3856f0af200d402385e7097e28b4227836f16ad17b62c3856f0af2011c01a85e70bd712fc516844f06de2d5a2f3cbdb12fe283c4fe42c18042006416682c1006a09dc47885da806b00d401f826e8bcb251c4a285228bc73c5423ac55b1e4e091a024c47516a1011e023805304dd0116022804904dd1786010801916a20c5c13b45df8e522fbc39544c1905e13022edc7c11196148c46045d786ba36ba291c85d10b604da27ec99f134209ea21cc11b0275078e010801f003209d40f142d39ec63d9c7bf84390876054427e822907a6148c19042cf8b0e175c25f856f059e0b4c2bc8a2d089e0dbc5ab45d9960a054a2ebc6cf17b625fc50789fc8bab3aec5e98ebc87970f2c0e7444988923bda2e9c59517b2166a2e8ca2f0e91173e3ca8aaf04f50dc64bf83708103020409c45cd96a237741a282fb9bce37f20f1c1e305f509d614b82748b97102c2e2c5a90b3d170e415879d1049103e2078351070e027a19ece03067a37746f345b9871606422dbc2e5171e0b72268c3db17920f62133c4d100c5060e0c18267027516d62858b62850b2d442e382848b5f0ee45e383b68b5b12845b145a18aa23daa1d5c36f0755163e2768b570b0705ec1c045818d3a04ea2bfc50d16ad15f637786ed026d15de0ab83548ae32c5c576456d8d2a245c09b445388a62f2422845698ad22d522b5c4ed000604e20cbc9fd032e0a022b4c39b18120dca2b3c00308da04e22b2c179073d158e4eb813a851f2d441478b870515))) (q (q (ReplayFast.packedGroup 6 0x3c0c0b74331943e1762191c33106451a667598ec882df012c78c816e8cff37f41e043bd8cfe0fc21abc0c10779068e1ab81a28d2f2d54556891b04f51a4e36a86d9026d1a3612e833e88cb11941c9468b83ae0eea344c0af0e9d0db62fa836c8cf73a6c33d449f8f9a127a33fc67f1bf915461b785508d0f05d409c46858cc21d4a341c053089d1a0605785428cb712f432d441f928e251420f467f868a377a1e1c3c3064507260e48f7c86db12c41c4836c87870d641e1467d9d263a9c1a3832881bb037439245b38b66165a33dceaf057d19e62da825b1bf90ece2de83b28cef385c0d74675891203b4077822f044519ce7c2856b1f0d19c66d5826a82cb0aa40b28aa08cdf10842f1465b883a196a334c0a308e6113a125c5a9049518ce20e86328ccf0294149465d8d2e1972331c1dd069e04d215fcec5057d0ed635283b486730c1412e431186220ce232fc03f00a6114a32ec84d09f10e161f183848cb702a4226464d90ba0fda263c25d1ba50e6634e839886b309741df43039e163c3425584c684530c0c1ac82288c8f3a7475744c793ba131a322c69d13ba09fa30fc64d0515186e77f86099d8a0afc77546078eae03f43a945cd86c60f8c1ee45b59ba637742e68de70cb915de57d8aec8acf384c0d1456184ba374c6f344ff88ae010427f455d86d211322acc0ad0c3d10a612f8ef1069a0f46781842907a2012c0b7c4fb086216847be8f8d064205ba02ec66d00b9154602081d6892b125415f428996a202b45a8829b06260a22088cf8502223e1a2a2c82b0f220de2133c41b04cd0db620a849d01be1242174c0d105e20ba20cfc19f068e0db229fc5a30b350ca6194836c8a3f212c42681368a2b028409c44f18c362d42275c6550eb20ea2264c79f06f912e65a787b7155e17fa0f0c41503c1032e42e80ca893f23bc46040dd81ba1ca224acea71d260d1c25c423f8f921e7c11f40638b7a018c0d0859281971abc065447d83ca1a7413f446d895604e4222cf0b08da3c32221c481027510867858f0d0956159c08643f78d2a08721e9c5f903cd0f1634e84f0856737cc1598df4877b0a7c17e866117fa1d4a1d9c41504450e6e205847c83ab0484080813a839f245c2644155879605541288ee2839b0f4c114417792de28b42c34155893e05542a28551039e12540bb81d5039a3c8a1cac54502aa147a1b6c49f07890d5e0aa854507790d3624f84208493127c124415d82aa05720dcc49f02aa15142a881b8833f05542a2819e869305542a28356866305542a2855c838b05542a281c4836b05540da410b82aa042a12ec54504b90c762a2815506390cb62a283f6801715140058dc51bb5054632281508453191411442bf893e3b6a15bc5451b8509ae2a28dc084bf127c76e423d8cca181a0bcc6db118105be322814f0a2905a612d8ddc822315ac0a284ec821f043c088827a824b0cb42b040d9844608f40ee40598dd20b5c15f82db05960b4406880d701b62d5432d8169128a251c108897b00b203644a28947127e25240a1853f072a15e45a8816f0d560ecc2da826a81b30b5c15f8b550c1a1ba416d82cb05a2034406b80db0cb605a44bd8945128e08445218afb0b7a25241b7828303ba0db41a78199069a05e413d8373024a045c06c836f169e13cc2b887c1060103665a7878d0af2111409d800302720bac23988f10d5613a406c40598dd20b5c15f82db05960b4406880d701b62d5432d816912f625144a3821114862bec2de894902ae097c0ab81430af2111415b8059070213b419b866106910ade1798aaf169d097e14181dd069e066413d860c82f30664215416992920dbc0ef85d30b7a050c2d58593127e251c4a2857912fe05bc1ca864704be0dbc1cf866d06de15642ab88f30f9a198415b8145066205e441281690f3a13b409d8919169e2abc2bb42b792fe0dbc0eb85e707b9097e1cf85590aae23cc3e68623022a207412f839b12320adc53f81688737148c27584450c11097e12f8442856f055c15b434986de0e7c1988b4f0f8223c42ac855702f2208215bc39b186615da0bcc145169e2abc26089190aee29fc1c0416f86de058c0b7817b02f20cb402c8b510a461aac3e683b3045a16d413985a70b460abc15b81d70cbe19b40c083dd095a0d2232fc81d0e921564140465d9bfe37241df465b81b6035c11746538ad60e3a328c2af16c51926029864887830f040d1464d82c62072325c52305d5192625f8a2d089d191e0af822e834b12ec0d245d58baa3a9a322cb571fa617247ea433d9bda0cf2159c2b7056604e22a2cdb7047636e207bcb511bbe37ac2a240f181ee03c44d346438b423df2320c7b7154118fe1e183228c7b0134268463b88aa2e3422b444183da101422046399b92096c6e882fa852309d414841ad82aa06b21f8cdd31bce0fc230dc0ad0c3518de2f68eb28c6b170420285a90b2e2f9410d463381561132318c85110a604da156c1d7055a1472317c9a31856269a0d6c52903590b3e17a84b1059d18b61b184bb07bd15b6215856d04fd15965ab822f06de15920adc22f02b518ae3ea837c898f11b44eb84c68c530dbc2e3855e8c4f02b42034625834637f470945918b22162416f4407889a2f5422741a38aa2068a191c551064506be2a881ae850b154420341898aa206220cfc551033d0906142824116a1) (ReplayFast.packedGroup 6 0x132232cc103135a275409d433596ae152c267833488b310140f68458846b16f411a447982fa0e3a204c47911b21a7c5ff840884072d3c32c82028d6303540b58d7a806f036c01e80368d5b24fc49a8ea71d2618da0d2c5e90349124e5a787b70982124a070cb4f16aa1e5455785d103560382347c0b5026d190604b811a88bb16f4202845c832b20cc0ca45ad897a0dbc2d645d196aa1e5455781228b9302bc358828a8a37146c09c4207836e081a2bbcb170aed163e35685988aef25cc521857688cf0dbc25e845886eb2d3c23383748987283c34a86c2891f1a3c35181b0879f2d5c1b783ce89132d44010801904560baa19cc1ad06710e561ca8b4e837f0dbc0df448781aa05ac6bd428f96ae172458d40f38da203ca074c0e9169d00de0088036838b2d5c5a88175051e01d41c04169838a05a2142c987050911fe42a81ba87db1b8c5aa437b958e1902159c38b05650d4636683ec818b21242e840c3818a030a127c2f502ed08ce1198592810b107412780d701090c6e4c886d88003106c000430d91c20c32065c975019502ee00780ba84271af45a741bf8b8e113a0a4c991090d00b61ef802d07a9028630a86c716a2028418d40df81be2d3a077c8cb0de103b655c8af502a5037e5ab89f313d21bdc0768b5501de037c244848f1292052424489f3091e252423f83510db21bea0a4c149134a066404f86fb0db2018a0a4c1bf0471037e5a88b55129227cc4f486f701da05245218aaf0912123c37580df0bbe0dec2d5821286f709145aa837b16ad0526244848f02910dee3ac8757098616fc2d489a50242066414f809f0f220bd42c7837a8e131e440bf47058aa20dbc1ef470396062c145b247018b4e0c9237cc5eb154103b607780ed045e2d5a37bc489091e252437c8b570d2a1bec04f819916aa2abc37b866a8df70bd40a1857886a30d4404f415391c2054a37cc0ed01de08bc5ab46f7837e08e237ac51111960b8a379c29f02761aa43a846f1969e1ecc2ff46e596aa1e5457e812285230a445a846e38f2a2bf41bd46df802e00440ee85c108991b76338835d169d0ce66c78b4f1af60d7419c461d8c3a0e7a2fdc2f10b5208e42fd411b847216a403741178236045c0bf458396ae16fc2c146d990ca13e236bcb5706de13ca0b4c1690acd1b4e30a82c486cb04e40eb83650c211b2e4bd85868d9301b427f46bb86a61102201cbcf07ad051e0a38403087d0e862de822f074119ae5aa89470af20aa435d400189ba000201bc1b7006d16766e880f71bda128a1dec69f141e1ca20c8c66d0cd6064218ec36f008105a60d683ef1b2e19c46e9831d077a05a21e0c0af015a0b1a191cddf06450e464bf897b0b7a167212ec3910d42283c13f41a386ba2d3a0b4c1ad07de365c338830504ba0ab46e48349034605a41e046c78032006c00e831a85d3152417444d389a63e2a362c657073911be2df85968813287432c872287db23cc23742af88120fb415743cb92fe25ec2dd43c7879618fc33e83c68d870a7c2ef43f581561afa1f9c3e30d850c7e18f84cf16ad0cc61248422863f1f0436d88cb06be2d4447888c10bc90c3655c833085731a542ef42b38a720f9c19941e787c60fa40f342af9be637d415c82b3055e0fcc1fa42b1861a0c7a0f3c2b103cd1b0e1b183de8c3720bc1bc4605922e091a070c0e106f507f655d879503f9011613a8045027115c613a82608a7f232c302407d80fe01f21ecc05107b109ee5aa8aaf148609ea03ec07d071d0ad623a861b1e290ac615a82b102710ea6267853e87272d5c2de8570826704cc1c940e98caa0ea4074839c808b024402244f596ae16f427a46c18cda13422ddc2310b82165a0d2c5bb03491afe5a885bf02fa0a1a2a7cb510b7e153a17dcdd105f6159a35ec32706ba19c235dc78d04f5056e5ab85bd02b51ae602883e909a1124625884908b6737f40d7416f9326265c7868ee308460adc0b743458b4616ca13bcec904bd06e631f834504ed05560dc81548d4f043478a45d191de1f340bc400994562c6447d8008845b19ac2e841838306000c15941a98d4e08b20a8c151035105e646481788b9708c42e54357817e0d5a0e8cf1503a11ade2f78eb28b63169c2d846b58b562bec2e945958472085a0dfc5ab15f616520cec19d037d18ce2e08632842f101410b40d98b7a03640ef46b394f204ea1cdc39b17c619e2356cbe30b2907661c481d88d4b042c182469b9d920ada33dc4150ac919e620582168ca319ec77546038b52025c13745b18b46100a29fc5b10a7d07de18581f68acb16f42c944d39ec60f321e8c3c90c050cfe33a83d0855b37246e8833f0cf10aae7828f1884ef37241a4863f02d20c8a0f3c2ad05561472050c0a104ed030e06180bd03cd032e36980ca881337cc6fa82b90ca110067c283371f0d0a1658b84d2849b0834200415b8026003c2b240bb849a004c0ad40b58176218c05a41c7850a071a0c4c189038d0d36142840883670624204415182a206ca0cec1510339097e12f834c8ceb097c77842b784be3bba06ac0d5056d06be70c81ae84d736b4135465d8b922d5a167c389059d03d60ca80f4810328b404045d9972e19d21a5c60f069515162a28b4e869f00441a744e188c6138211fc97d0cb90336425823e8107033404145178c1a145a1dec3bd0b690fc61f885b482df)) (q (ReplayFast.packedGroup 6 0x290c1058b4e802b28bc03185bd0d7a009402c836f021e12fc06f8387002e004400a802d07aa017408981a080bb004400a805c80c716f4087843906de0e7c1048513129100ce00b801109ae077a014c4bf026a28bc0148104804b1af402c836f16aa043c25f82d705a20b6c374843901e619ec2de80330b260dc44a48063004a03ec1cf802d00c1009616d82d1021e12fc21c80f30b7a164c1b88949128e25141b782cb03be00942e683dd07d2192c1a88b4e81f716f42c9897f0e16174c2d58a0f028615e434a89a502421f344a389450bd62d3c4658aaf041603ec52e84c106ed03ce4a4843916aa1ba408c82f514861f340798b510ab62d3a08ccb55023217ac2a58a43043e2d3a08cc5bd06de043c25f893f005a10e435e836f073e043c25f803300b20182079c3cf0c2e2d3a030c513004a0464104805d80ba018407941ed805a04e20f0c4ff0705076e20684130baa3aca0d0c13503ba1572096c4bd015a0da436f412b835a0c12051c12d014604aa0b9cd970ce105a650786d5057105762ac8b5082b717c40f040e7804600740f640db8092187a066c29f044d0256185831916c502064b789ac80c717cc5ab854b072616f41b785b9071600941ef84f716aa2d3c1d38267012a2d5c2a5839309ea058c0a1807b079e2d442dc80250716099c0d0854b06de00b428d81450cda17cc2de86b500c602042ba86bd0e0902060d085d3072215e443286950439018e50787b704ce06842f980630e1625fc2bc8a930d2a0204411409583ba093c38240818242130203dcb570aae056a018c82f072d00be6f58e00802729d453d8b64801f2d5c2d4802f0026003c2b2402f927e1ac400580db19ee06b41f78b570c7208e42de824b09ae039c685852902ba1b746eb83fb1c160e6c2d484050a5a2d542ca89351d2606cc7ca85e90bba0b2415e8f631dee3c843688f751f823a9c1b78347083202040178e0b1f821ac411c80db19ee2d5c1cd8639080a16a42de824b0b2a0af416485dd0bd214b47ca84d701ce24d4040836f09ce13940b48031097e16a42028b550496118c36888f900f6118404a865f09d218ea03dc49b066e179c4cc89970ad22d3a018c0310aca01ec361402f9f0a05cc27785470aae0ce46e9833d0cee17b47598ec904be0cfc24a856707e216d41568ddf08b60a6c0668293005e159403d802503f212fc34441739f0a1ac40058cf7035a0fbc685852902ba1b746eb83fb1c163a4c0d98ea7068e10645ab836f0b7a3bdc79086d11eea3f041c78169097e05cc0ed8ec91d6617b433b833d0946374c6f582370671076e0d683ef02ba1b74790825f067e12542b38689019a252415684d104120ce20b9c6b1001633dc0d683ef1a16057436e8dd707f6382c74981b31d4e0d1c20c836f0b7a3bdc11c8fc11bbe076c07b82790bca19dc1f885ed0ace1a640b9423782fa37720b9c495085105a61b785bd006608da040cb5706de002c0d683ef1a1614a40ae86dd1bae0fec74981b308c63d8c5aa84050b7a16a436883e307d2079c175816902e6007c04a80810c7505ce1f48b5503ae15ac0388271169e1e5455782f282d30f9c1578b5706de06b41f7852902ba1b740b48677067a38046e98deb067211e46ee41699f0a079c1f483e3179e3a9c1a3841916ae3a4c2948ef71e423dd42f68eb31d92097c19f84950ace05a4277869d035a0fbc0ae86dd02ea05cc19c85b48d3b1c1409c85e7012a25f420f826e82d32d5c1b7838f03462d5c2ab8d8f1f0a3a9c77b8f751d260d1c2f684191d663b2412f833f092a05a46bd463b84de033434444798aae11e231ccb5702ee0e6e11c8b97073517965a88b55099e118c67b8b4f06721edc55783150d7e2a84057881b10321d2206dc5a916ae036c06b8565880a0e8221cc46316ae2d5421c85eb17c2082c5a74439821e28bc0878b570d7a0dbc25f85bd006608de26c822f00f6041601283d481ff0f744a440fb9196283c34e85df01fe03ec08281070e0e08dc4be8438896f2b1c25b445b895a116c31d444b89620fca1c2c67b0b7a164c507897f13f905be2f286c6821f1af45ab805919ee06b41f780d500163dd42b28ef716aa0b6c16882cb0dd2043c5ab85650dd2136426b82f50e1d043e26c84d701ce0bd4685852911e624fc0ae82fd1d4e0d4c49a86dd06de3a4c6eb834707f6112c0ed80f7070a0d3420c8b4f1bbe2d4426783530b1e16ac49a8e93127e3c847ca85bd1f823d8c5aa8351155e251c4a286310c721c4413c81af049217b434485870d3205bc087444b88c61a2442d879f08962d3a1c2cf850a42139c3ab83848e233b8c36585948c9b25f43264689941e251c06489fc89e32d442e084f0870b2d442e0828709e21a221a9c97f0b0d082e557820a843f2abc10f41ed83da0d4c1c2470f92f61c3a25dc4bb16c51b060a2827d03ae1b02387ca0f13f91c3650489fc8acb0b6c16880df0aca2d5a2e2c5bd0b8915962c3897b12fe1592385c5bd046517862f08b508e0f1c1c37e827e8df716fc119449f8a46127a077c0ef169d1bde26087fe87b3075c2ab83d90a351bc647885da86eb2d3c557864f06e91bae5608aa715411b8e75380c708311a6675380c70d311b663ca87fe8d8f1f0429f46c3804a134203dc07b005204d235ec17701bd13264298578845b23cc373822c87eb0fd45a8448d891a) (ReplayFast.packedGroup 6 0xdbc016447d851a379a233c39b096910b65ab836f0aae0e3a1ffc5bd0152119a1facb5702fa0872101c203169d0f5e11786fa875b118c521832316ad0df618f8d7c84b328b42404243848602ac12c829286e32d4418a82ea86b70dbc2f383de800f2254003422b8b8e08ac18a817d0532199a095cdc91af604ac6e881b506b50d86507837086b737241ad81a2869f07cc1a7435394a215e21a7c05503f1076607581d885232d4418b822b003e00842f08ba5052108466e48361042210b421042f9897211f409d42e781920ed20d7c5b306a606ba103c13f0a9107de5a8822b03ed07c6521816683df1a541eb4167955e1edc55040bf9eea10da042c2b901ed017e5a780bf00f6017c11c8b57081a0c541af81f10b0a0a0c0428206817f01ec02f823916ae103405f84d70b0a0a0c29540bf80be02fc5218b54817f2d445ab85bd02ce058c11f805f109e07bc2bc408582fa16f420e80bf0759017e11c8b57010a0c540be807b03e20ffc5aa800d06ea077402f83f4810b021420e841b00f60dd2042cb51047e02145aa8a470af102165a88b5500bf08fc11c8b570b7a1e545858aaf00be17cc1b7847505e6091c0d5857903320be418089490286212c35c837d069e058c042837480bf1034019805f050614aa042c08505cd11e62ee85a50b310216042856a8317062c09d43219f2a0c8223acb55148a141222ac32b08a911c67b184a888ab053c22a4257941a236c12b4459839a054222ac1cd0339114e77f83470c11113e0858d7a88973d9c22543cd879a3e2a219c5a10865112e2d08f7e884f3c1478d43fd9e06109a1fdcf031e350cb619683fc8017002c1fd443d865a0fea21dcfc10875053e7e0814e839b3f040e641b18d4206c20f0c1e116ad0d5632e8652849f02dc127428586aa2d5205dca2f017506a64278284829306a45a840638daa052201bc85900c500360068036851b04ac1464439849210920f8cb5709ae07c21aac91914fe0d52214ca2d0b010d9e5ab822f03e204d20f0c13906ce0782209ce93096904ce2578132881b2d3c373847110a21322205c3930aa1100e3538474814b0294230845287ef252426842119bea08446f940c78046008406341a9911a06a205dc4bf0806144a02fc05f01750e6e6ef839b16a10b5e26382d685970afc165428595fa0a121f8c6b7074d0ade74d82b68737131c1cd43ef898e1a3215bc2c9056d0f96118863487af0484303813a878725ec57641d98816125c0ec4341905e0d021dfcb511bbe096c1e143a7868e1a6a17dc25b05f50e6e6f3839784b618921cacb4f157617fc26086c502750a8e2a582a285833a6c160405b8cda016a1c8c44f17b211521bfc97f12f6164a173cb57071e2f8c1bf42e385ce2eb4171429196a21454148431d8b7a0c721c3c36f0b8e12f4313437986ba1a941ac42d19b1e0b4215bc69b056e17547574375806e04d21b8c6cd085d09fe1f284ad07bd09ae4bd897f046906b6064827e825706b4338826b0c1604aa1b4c5ab15fa16621b0c63f03460d621adc68d0c4a0af41a9c25b05b90d460b58d7a869335ec085433f8712112a02dc05b10390ce62de836f0cb50c9e2de854084e3101413843238b7a092a151c36f097a0a8a182c35b09810ba615780f685470d84151813484e316fc11882708407236410142dd9bba0d6216bcb511bbe096c6f385b28217042c338826b0c161a92168c1051b2e09ac0798d7d0d49037e19680de8313002c15783fb01ee062215bcecb056d0b2e765867484bf3b2c12f41db8bde076a164c5ef1d690b062f68eb4835f37fc0d742bd9bfe159a15dc4871ba90ae62438dd681ab03546ea42af81aa375a005c0d500150ab61ca83be851b0e546e941ad835a0c9a144c1ad07dd042e0858326830f183c0c3424f81660dd210fc51f0519084e37084c281632d4405682ba80c71b8403140a7882a0d4a04eca43043d00de1c680368137029c058809d01360a220d9c983049d039e1b180e682a72acc50b815281bf0fec06f41898cee062206fc0df0311043e0628e931269041608583ee805f2d446ef825b005d03160878d7b02d603540d98d7b02d6035400580c51b9237541fd834d0b3a04120d9cb511bbe0abc12d834d1c0237ac6ea8dc90376214c4288578818b0314087cd7b02d6035470581b3055a084c4a48b4f01e6042c685810e855f377c5a8800b04b60ff2156c00b1bae0fea0c3c187051906e61a481b9064501d603a8260831f008c0c7400791ae001a14ec41505810a3609b878b091909c62d485f3099e167a133c5f305d1098e04b806e83e32d5c1b581f0849f21941fb423794461c32093c4cf0be6049a113c163043b14d427a41278472082208cc5eb0cda25ac08c40bf8156098c14940bd818202f405f8129024e0cdc541421191320a745a84209880a17120dbcb4f155e05fa0d0cea7068e10620c7c01d06c6116208cc4b1031d044e434843c821f24fc2d68b56820b04141b78b56820b084c0858d0b02d604143388d971b1e016c49f84bd021e0f5c5e783d4821f155c5ab410586ba2d3a07dc01d0d7503ce6c7835d02e5037e2ce867681a706dc16e40cf819e034c1bc40639322123a02ec85b0c55005600a8b5680b308441a8402996a20294324828c804b0e2c35c4017806613640144015821e005416d82d1004a00cc5aa85eb0a96)))) (q (q (q (ReplayFast.packedGroup 6 0xe9410f412381521b3c5a7800716ae16f41b788f90f6e046411c8a0f155e11442c786eb154216ac56281df015e150c4fe81230cca1cc406485df0f1a17da091c153155e251c21f80c9099a1e3409182f314f60a820efc1530f6e2abc5508ac50bd61bac0038a0f085e23e40ef81530f6e2abc5508ac50dd627ac110820f099a1994064878d02460bcc53d829e83bf27f451284e9017619b44a385fd0ea62d944ed89a908561c1c2b686ff12321e3437b4119955e2d5c1b785bd000e0e2420a84b108a2113455080af0232083c4f740eb8276246407541619e423bdc49a82be81c7082434d849909f6074c32386091dfe178c0e4843703b20b7c0ce40e18d9e01ec5ab836f0aae077c1468384815317cc5aa85f502ee001c2fa86cf1e422ef413b834719ee0a242948d0b089e0abc0058f751dee09442028935075a3d8c7498b4f1af602a449f8aaf0f6e038c7058ea70df225241a68677083218dc0b0804b065610c40ec8151039a08dc32184fb07d60c84070812a86572d5c2de800711f23e147c3850f0e0a12fc17e849b0a410c8616082cb096a24fc753416f91e205ba070cb4f155e1b3c11f8b0b0f2a0382136cf7504a204f47b181d304d90c2602584fb04d90c06321823684ef17cc13b42f9839210dc0ec815105bf0734238824c8593063c025825e84ef2d5413b823f083d09de00385f5126a3a4c49f8ea702ee3bdc7908ee3068e33dc14485291a16113c1578f751b9216741648277169d0b26705867701be068409583f1031e12d43048eff084e13ec19d8f6304bd0afe12f8e930ca10a8e03d8b570aae0dbc05381dd051b015c05d427791e21b1c42d885d0af1097e77f825f084e006c00f84fb0ce609b63218433029e08dc22c425f9dfe109c27d8643086e07640a881cd046e0934259866f0951095e77f842709f6190c05f81d9033a073411b824d0802110c25440318caa00c2126cf8f064109267c7832a829f3e340a742379f1a0c82114cf691ef1082674e82c883f73e5411441d99f2a10ea0e2cf95061106c613b83fc8353097c1fe418f84920ff20b0c277084504f613b8424820f097c21240e3851a0cf2047c2bf1dd9018e36686f080232acc12b400990b2018a003c01116ae001c5a88949127e08c42df82910c2a04f2003c00716ae049c0084007800e023c00481a916a900260478007109e00445ab85bd097a0dbc20380af00c62d5420f4007811e004407181d916ae2d542d48239148605844c380090c321bac5a780b5041a25141268579020e1a4c57a86af03f606c411b821516ca23a446b839d07621bf4003826c82c3290c11c8339127e0dbc17c8208827b12f4056818f0589038e0478b550be6290c5ab893f01c60a442c28b4f0f6e25242bd858b038a2abc29781d706de1842083caef161a2bb2071c08f0be62d545218585169e1edc557852f041a0e4c2bb80e280132b1400440e3927e023c2bd858900222d5c22e83ab097a252423082c4811f0044202801116ae023c2d482390b1d023e49f8239002216a45aa8b570be62d3c55787b7011e0e341d6836f011e14bc15240a9928a251c47786db0bb5023e047856480bb291c3cf805c81433dd47b48f791f1e134c22a401196aa2d5c05084cf08c6004449f836f047202a41c682de8153136411781dd0151028600880e316ae16f405082390d6a283c1bf80c30bf22d3c3db84c1036e1e340838a430499041e1d9816080232d545ab893f06720dbc0088463099e0be2008cb570472038c2de86b506fe2d3c5578011028624fc5ab87b7141e0dbc25e85bd129215e40d6869502d219a409089a5020e13040db879114ba04ec30980030c3a0d92008c93f097a2d5c0718b4f0f6e2abc1a782390b7a0dfc507833906de07cc0b2813d00220a941518301148a291c154869302d21cec4fe416596ae0dbc2de80d903ba290c0b2434f96ae0dbc2de8415071211440b2c6130481038e2fa817702c902a64b780e3015105864a281ad0d2626cc0b0416596aa2d5c49f83390be60dbc0b2846305f105964a485f3169e25144a38aaf127e1edc1a78b5706de16f405c8143148e0594309825d054a07721a7cb4f0bea25142bc869302d21cec34442f989b208bc0f982df854a0a9e5a785eb02cd06b64a38a0f0af21a540d6405b82c6016a12ecb5706de12f42f583af048218745e784ff009e03fa120cb570c3a1c120e7c2df026d02a605483ff139a09720dfcb0b12f2073a075ca0f0c5e0f142b140a196ae2d442df8317048a028405680b102ba090449f8053815a03ac25e8053037d03ae3148339097a075c1a781dc814302842fa8176814305dc5a88245127e18645aa831716ae16fc07580a1169e00144b78a0f0dea0a9c17c448796ae133c19c812d0a960f3c151424391b2090a148c0190521034e0698d8e88ef0fc415b8ea7125e3a4a070cb4f11b211d427e844701c1084e2fc8b4f0f6e283c06184c1036e1e443c682130af10b4e5a788d905a500c63308030874b193c23b43158f6e2abc1808486860b20b44188304819b3e147c384b30a4229fc0664243905e195436c40d3874a171c0be83150486034a066c65501990b4e3e282d2890f25241ad44438956178a1f5cef704a21262156ccf71a1614a415642df8f3e09520acc511169e0b7c37a8159034e15141ab844280631d641f580308903) (ReplayFast.packedGroup 6 0x2d442df8ee3127e0dbc0618031000e2d3c2fa86cf127e0d1c67b82890a52342c22782af002e03dc1ae8d7b036a0b5c00581c703423a9c7718f2101023bdc7ba803711b20374070840907e23a4c0c784b50c123bfc1fd84fb03a62d5425c840305f1030e5aa80c314862abc2c485850d96252430984bf048103760da844f0736382c20640c381023bdc00b8ddf19ee001c685844f1b92122c14482af01ee2d4412d85b30016071c0d08ea716aa24d47498637068e1a6c0c78f211eea0ab433f84b50c123bfc1fd84fb03a63d8c0b0403792f600c42c48b57002e2d442df869f160217d436586cf141e150c08e80af128e00245a785790c1e0d2c46c80e10f1607544374031802e2d44003823116ae16fc01880370d9e2d3c46c80c3046610145aa846306d22abc3ca84b9154217440bf880910160a7c3a986810541030e49f8cf70512001c2948d0b089e0abc00b80f700162d3c1ae8d7b036a0b5c0e381a1068e3a9c0618f21006e00c40408ef71dc6102474986370d36063c06e8e0b11e605e442988510af10376771834719ee0a2400385291a16113c157801701ee2d3c1ae8d7b036a0b5c2048e930c6e1a6c36788d9141e111c0408ef71eea0e6c25a86091dfe0fec27d81d316aa3d8c12b40d386320692061c01716a208c401b8b57010210542c785ab0cf613645aa8033006216fc17a86cf0712136c167849114221a7c2e7844701ba03ac25c408f8a8e0f9c1ef403780622d545a78a4305a62abc3ca8167036e2514403860f07c200dc37280ee80b33e1420b84e703ed00c65aa8b4f155e005c5a88231011e24fc5ab8081006210545aa8a43002e2d445a785bf096225ec02c85510629023e047841508a20dec0408b55082a1144557801716a208c45ab85bf071212c455081190bd6069c13c8704811f2d5c00b8b510b7e085c7718f6316aa2d3c55786cf011e0dec51784630709023e0038f2119ee0a24685844f055e005c07b800b1bbe37242458b5104b616cc0e38d7b055a19fc0ed8b5501023bdc7ba8ea7068e1adc1f881b10096058202ccb57002e2d442df808116aa08c413c81a7023100c65aa8a4319ee0a2400385291a16113c157801701ee002c6ef8dc909162d4412d85b3038e35ec156867f03b606d45a7835d0462020477b8f7516ae3c8449a893f1d263a9c4a382c1068e12d44a2832100b206c470583bf0cfa023c77f83fb09f6074c4bd831507d20f8c018830302220dc42f184311b1e07240aa812a81032d5404080d312de2c2c50780c30d3e0484077cb4f155e1edc31040d381a6005c5a8824502ee2d5c2fa840f0df6136416740e191b213aa069c081000e28b43678a43169e2abc3db88d90f2a059c372824306ee17fc40586f2810302040bb85f48103001c06986cd11e60d5c00b8b51046206cc5ab85bf02ee19e45aa8b4f155e03bc0f287cd06c2038448c8a0f010216ac14e40d381a617d40bb40d3927e33dc00385291a16113c00b8ddf1b92122c5a8825b1c16189411881b316ae16fc0bb86791dc63a9c1a38b4f1af60d740da83bf0c8e182467b8289000e14a4685844f055e005c07b800b1bbe37242458b5104b616cc0e38e0b0c4a076c11881b316ae16fc0bb867906863b8c1f884391ec60aac0de8b4f06ba2d545578d7b1eea1b3c2ec8a0f085e056421881d9033a073411b864303a20f240cf803301a5056651686cf169e3e147c380cd14fe2fbc0ac41b382ee06cc2fa40e1969e2abc07041b396aa05dc57d89870426005c5a88b570b7e172c20784d9059d054e21b824d02a506be11885bf043610441eb4169833219aa0a9c1fb038a0542095c229049a07140ce81fb1ec60f3200bcb55002e06cc5a780b50af1048e4bd838b0d9e2d5c267854d02ee24fc387835b097e16f4151840a81c32d3c2608709027502a615480ba802f005c5ab812716aa03845078017044e2d5c05484cf169e23e4367838b04720ecc35a826b13fa1edc25f8a31144a06440a9881c81d33e2412440e1802e02a45ab84cf0472038200bc01701522d5c2de8239042d005e5aa86cf002d038e1f781ae8177148c0e74017802e05dc20a8017169e001c47c8357155e1edc0548b57141e25bc12c82390b1e16ac2fc83d309821e440bf401781521b3c5a78aaf0f6e23e450781190472048c4bf89fd146228940b486ab0e82251c1548aa1037e02a43678b4f141e001c47c87b70232048c4bf89fd02d21ccc2ef869f1b9233dc14485291a16113c15786ab0e82251c1548aaf154217ac0b78e0b01be24fc2ce867703422d5c1b780bb1d4e107411c8f2106ba3bdc77183471eea08bc00b8057004e363c26282051af603a4095810d0372038a0dfc6b502a5038e19880e282a7054c05486cf141e10bc3db8b570b7a23e407085d7098a058c413882f0982085448c865882d302a447c86cf169e1edc08c8a0f024625fc4fe8239037e1edc05486cf000e23e423180e10d6a077c332873702d20aa20efca0f128e1d4c26282a90eb207ba0dfc209037e077a104ccf70512001c2948d0b089e0abc6e4859d015223e43678b4f0f6e0464507812312fe27f45128a31127e2d5c1b78f631e4210bc5578ef71dc63dd43758aa10bd605bc05d8e0b0cda19dc06f85fd0ea60684381875902a6148416a8331009610c40ec819d039a08dc32184fb093211dc09541df847e)) (q (ReplayFast.packedGroup 6 0x11e4a38945127e25245aa8b57000e1edc023804104721344032858509b2135c3008027026a04fc347406596ae0dbc4a4894516aa2abc01a8ad515b22b6c60f865d07060e7c0b182550af213541da831b032e0cdc4ce8372808f1f044a48b55000e0004178823916ae2c5c1b78ad915b61974023832f013a25144a385eb00ca2b6456d8041008e2c545878c1f097e23c40c986e7118627f437581e880cb11343828241015e15cc03786a1022602ea023c041006a2d5c58b836f15b62c545878c1f0cba152c10e84cf0726058c0eb831f11de011c25f81930dce0604461882710620b0a023cb5706de001c226870503c202bc03c822c80830db40034035806a001c1784035800e00045ab8b1706de2b6c32e8239006a179c02040358aea011c01a85e70721005e321801680bf08544ea83048063363c0404017829e12a4074801680230fac0084017839a0542008cef7020d003e1878130801302cc11e400186da003c23f8001169e2abc5aa4001802200245ab836f0672003c49f894900022d3c5aa87b716ae16f40688a4302ce0bc437c82a5045e09742eb859100ca0772004c00916a2003c4a389450c1e15dc5aa4009928a251c49f801116ae003c0bb862906de12f40568589014600245a74011969e0004007805f16aa24d457e8a431ec6342c1a38f7516ae382c0878f210f6e24fc5578167048e3a9c1f686f9128e2b140cc8949128a106430785bd12f6005c1e18b51025200c40078b5514862abc1f680010f6e251c4a2860f15fa0f0c094801116ae16f411c8167158a1bac2e88795145a11ec1f0834b02c6201c4098815019e120c3a589e70d5226d42e4813b031a08040a680e5092500c61478b1d060e00c41b784a5080a14cc05280b080633b8c77b8e931d4e0b446c780850cee18dc0b387b7155e0d1c6bd80d30d4a12d41658029009618240188eff09f6190c05e83e9062902f606c84ab017a0c0a06cc5e30952054c7c482430221033e177818a816315ac1aa80e70d0d005e11f841e801308fc0c3400196ae003c5aa8a43169e2abc1f683350a1608740b18b01048e066400081fd0566005c2a584cf01620f3c141838b001e2d3c49f854b06de09fc00087950f6e17cc00482ed128e094c307820707c102c65aa8b4f16a2213c47c8149016100c677b83fb1dfe068c01840b18f2a2c0411f80b50162117c26080ce81630a1419a408d8be60b94041854881032d3c6bd8378801f003c4a389450c6206ea029ca470415003e0bb80b116a2091402984a5011a382c790805f080a170423c8b57001e0d1c052838700120384685810505a2020407b81890cee034c0ed893f1d4e1adc49a8e93096a0b2c1f584fb04da3e147c382f70ce6105c28582ed0086050404b810881632d5411f841e80a705dc08e80d916a20914705805f0b82034c6858b5709e20574058817b00a624fa06cc1771c1635ec0b5811d00be363c5a7835d02e6062415c80f70cee076c0468b551e423d8c771893f126a3dd47538e93068e0fc425a80d8814710745a885c1048a034418b815d024207740f9805501460992090c5b700ca0a1a069cddf16a2034c1cb40d98c120362045c41d011500de790841907e2063c24c8036823b2d5411f841e81b33bdc77182c880f3010c1f4804f025e01e447c8194806f012c01b408d811a137426f85f30a6208e4300408d969e17cc04681c3038203645ab408d80be1edc1c585f316ae087419a854b09ee0dbc0b1853b0a7202345aa823f083d02365a882450ba616dc04681a7012a12dc13f41199dc60adc083818f0611041e77182b7096a3b8c22983fa81df1a9402c40dd81ba2d3a043c08703d903861b7845a81bb195c30d40d385a2363c5a78d7b06ba1a942b040cd84220d1c15a40c38a460b9c09b408186920ae2030ca0f12de27f202cc3ef072e0b7415e400b8d9e23e417e8681001500de21884fb0c86076411b81cd02a100c623386088053041c2bf81a8802f18145aa400b8eb21a12003cb57002e2d440038271000e2d5c267801716a2091400585f303d625fc0188a0f07161b3c2df859b127e27f425f8033083a152c19a836f011e152429b8393011a0f7c13f853b03ae0254014403196ae005c5a88007099e09140ad800b969e002c5aa80070be62d5c2678aaf0a96048c00b897b07161b3c5a881770f6e24fc38785e7152608741b783cf032218cc016816502c601840e182251039002e0038b57099e2d5457d8b4f12f617cc3db8aaf127e084c2f3834e800f001c3db8b4e80131554069400781022d5c00b8b510b7e33dc14480070a52342c22782af01ee377c005823100622d3c6bd835d036a11f42fa85e90bba0b5c79081c7006e10140048dc904b624d4156893f1d2619fc75381a10c6e12d41a3836f0596116c1f584fb00b2020401b8031169e17d45aa893f002e2d441188b5706de0eb44a48aaf0df2101436785bf0b0a090425f870e80b3092c02c826c8013020401b800700622d3c2fa86cf19ee0a242948d0b089e0abc00b80f700160d746bd81b505ae071c79088d901ba076c0618017169e020446c8037080a00c42fa86cf16ae2d442df8585127e0dbc1de86cb12921ccc25f8241001217ac1a982691541030e5aa8203127e3a4c7538637096a0d1c16583eb141e13ec21780cd04d900de0188b4f0bea35ec0408b57002e) (ReplayFast.packedGroup 6 0xa6400381e308e6009c04882f10522149c02e81ac806f3c845a78aaf0d6e0e9c01b80ef0222182403c841280fb2d445a7816e80f303045a780dd072a1444293405581de0154328401f8462007a014c2cb0051016e0c7857f0871015e04b84a5021101565a88ddf05f5014e5a88ddf01660d6412d867e8047012c01140498dde1bb44a280a88043118c010402385c2041a010c0e516ad001649f8b4f06c6046449a83e3129203ec01087c100a62d547b18673155e008c3e083630b820f8c1188463151e2d5c1af80490b46169c00284bd0c2202b41ee808f0aaa16c408e8b6305360c4c29e805b052500165ab894705522a3c1f18005023619b42f381f8809302ec231835f1eea2d5c4a382a9027e291c54785c1126a0f8c7538075128a111477180c7000a08c407080791e42012423180e1083608c406887c106c617041f18005097a18441ee808f013219b402a8135022e05ec092808900fe141c41083330982024c061809b015d0126685811b0cda07e422483310096041c32184fb09321a6c356806480471be419f81970502134433683c107c62d5455787c10df21344508805706c60f8c5aa8aaf0f821be430884d10cda0a042e080050046012403e87c100921704052407d91e62d5c36085010982020202bc07d00ae01ec1b3808a80fb0d8c1f187c10df21844268866d0c5a09fc1408aa10b82001401182310242048c479829516ae1b0426c84c1104e058c03e838f06660eec0b6803d01260774051408181020e3a052cb5702fa140421640498b4e168c1f184d10cda18b41b1827f07e60a042e08231014a0a6c17f81230092051c192811303ea0a4a091c36307c61844268866d0502001401182c711e61b04260882702c621e4145412186c60f8c30884d10cda0a043e080050046175c47981630d821304292411d8942119208dc8f301621304311405386c6170408c8947129225f44bf896f13d603242af87c106c617041f180050042008c5aa8aaf00a60aa43c685eb05e613442b5866d16ae0e3c0b1817d0a4a202408d4119969e252408c83f31292046418f8a93000a008401184bf017a12f4336862311e6046e36084c08233152c5ab40fb894a025c2d480fa822f118c2c140bd871602f2089c295062103ee01180fa80030bc40008640821f2c0c58284cc815306ac05440c38afa030a067c01b019d003e178800e804f1014013846a820300046e480d506a1037e06f81a080e335ec03840f988621a6c07c849902a213ec1808100820f10c407c823702020542000c001000d040e00080068203009c0e64017804e005a07ec027023100de01380368143009c05040f9804e076207bc027035d03be013825e81db009c1f240e9804e0c8a019c0270065039e013823481cb009c23740e3804e0e82070c0270b750366013834481af009c1d440d3804e092a068c0270ba5028e0138218813f009c1114079804e0e8a022c0270b3100d62cb8027800e0bc402280070176035c0ab893f04722d5452180d315f600d45a8851912f62d3c4a48b570b7e07c42f58ac51582009c20d84d706d6027c30e83830332075c2b483db0502184419b8a7d0cda040c0518078804f03640228b5514862bec5a7800701ae055c49f803516a21e342bc813f03e217ac5ab80bb047214644a481350506009c01c80d1097e0fcc28d8275072615cc0c240d192f602742c34027808a2d545a781f10bd61edc5ab8027008a24fc11c8b5514862bec01a8b51169e034407083e907c60c2c17540e1808a24fc11c8b5514862bec01a8b5112922d3c06b81570176001c1b780d107aa0fa41f383e3014a15c206cc04516aa290c57d803516a22d3c0f885eb16ae13641e7404196ae0dbc25e865b0081035e02280d312f62d545218afb169e2abc3db81f105e615bc5628a0f02fe045c076829f09820c1407e8101073100d601a820d0785034e00380d30176001c0ab85fa81a712945aa8afb169e09ec0038a430d2e066405d80970b520bc408d89490a661102068caaf14861be41fb40cf803200741624045808a2d5a05ec1d709a1022e06b808a81770004003407981f2279c13e4045813a01144bd8586808b28b451784bf000e0e2c02285bd06de152c00082f10472133c05a86d70aea01e428d40b785c616dc0e08282810b12d404240b596ae0cd410e80450b7a0dbc36440458a96120200fc019003e008402240258aa60092059c35d169d02962d385a3014902c6351869104fa1d4c4f18468815f2d8c25383f90265029625684ba814723b40f4409d86da001a042c3470c1102060b1882680f3024401f826e80eb3a4c1a380c5083101c60858d8f06ba03ba01fc03f0d0501be06a859d034605ca004c0b7001101966e4810501aa0b442ce8d8f169e35ec1ae86a501c500d601a8b4e80832d5c15283f3058a08bc30e403595b22d5403780350bd6059a01ac0410b1a0e4c01a81d7082a1edc032406f8cba2d5c1b780410b1a13cc01a858903ae0e2c10e8163083a106c2a4854b000e08e4037865d16ae0dbc020858d09e600d40eb854b082a1f04032406f8c0216dc03d81a703021edc549881c808f01c403a4041808e087419a806d006a075c5ab84cf0a961edc0208064808f1edc003800105e208e401a8b5706de2b6456d8c1f0cba2d5455786f9008e075c30e857300de1a8405a84f90af1))) (q (q (ReplayFast.packedGroup 6 0x3c84168859d0cee18dc34d805b009603bc30484b50035002e000897d0bcd0026000897d0bce08e406c8b570b7a027c2f485dd000e00242f580350b5603a4753836f08ae0c9c005811f01fe15440f3851d001e01a4039838080173b8c04e800112fa24d40018075017637240028d8f05760d1c7498b571ec616f47ba80b31c163bdc5aa8f211a160b442ce8677003e18dc47c869b00b6012c0778609096a01643528d7d141e1a54322800b0f6e170c075400996ae08e40748ee31d4e0dbc1c98009000225f45ab85e7063900260eb80090d9e02740008935000601d405d8dc9000a0aec1a38e9316ae0dbc7b18f751c163bdc5aa8f21097e12f44a48d0b03020b442ce801f0d5623e43a4400987be2522002c00112fa04fc5ab836f0b7a001c03d8557001a07740f9822f127e179c1204001928e2d5c001836f013a3d8c7ba8e0b000e3bdc5aa80bb1b923c8415489351d260d1c49f8ea700ea25242bc81430f922d3c55786130002101420e841b03ba3b8c1ba82a50202342c1a4859d0cee18dc34d805b009603bc30484b5003500065ab8b5505521b3c49f89490af22d3c557878d05e61f24309800706de16f411c82f10176000425e84bf16aa0aa43678579169e2abc3c682f30f92059c375800516aa202c0db4005958a2d54557830d000a20240bf400187aa00b418e84570e0a19b42b58041029600041c7817500d6019c5a8826104e623e400584cb0b561a8407540058e9a09f417e875b0eba133400986b280072d3c0028003044e1ecc5ab86e7063e007425e8341097e23bc011838b0a96133c5aa833500421b0427689451526002454a8825004a127a00ec00511de000c11387b30dce2d5c05d831f0046001c17882390716152c1b785bd099e2d5407a882f10560cd405a801d00760514048803f155e1ad409d8527050900963ee87e105e5008e4af895d103900163738003000a0c7c5a7400596a2000c0038005010604b4133400581763724002800316a2096c6ef8d0b0046122c33f8030800b1f345a8893f0b8208c4012802700522d5c1f48b5111e6000c1c5836f0a9600140c083c101b500a65a88003127e121c013809d01762d444798ef7126a0d1c00180ed1dc63a4c49f8ea7096a182477f807504b6377c7b18dc91e42342c082802305d2122c2d982c1056e00a4008804b09f62d5404e8f211eea0fd419a821d0c8601b40b180bf08da20742f186610222005a013c003152500960018a9316a20a5c14c893f0006009433680bd0a962d5a012c93f00062d44013802511e620740b1821c804f000c08c827480470b441be810a80432d5c2de86d6803b0e0c30e808707bd006e0388b4e80333bdc00c84b507a203341a383288033372402c808480072d540018945128e006405c80a9169d00663268578802b16a41314005897e00da001c09d02ee008400c80030ce602747b18b51127e3c8405d82311b92001c77b86e7000a0a5c1788603002a3a4c49a4015857600bc5a8825b1bbe0cb41188b570b7e18546858349091616cc0e381a11d4e3dd407e867f0061000e4a48015148a291c2be809d000628b40304003802a2914523857d013a3bdc00184bf0d11000e05d8b51046200845ab85bf002a118c0698ee306de2914523857d07d20074001809d1ec6372415d802f127e3a9c7ba87cd1e420d1c12d8ddf003203fc36983df0cda342c2f588f30692045449a848b128e15e40868e9300ea16cc06480b1066218dc200801a802b2d3c04e87cd127e1b9c011804d009e19b400388f3128e1bac1f48b5716a22abc0b38613158a0054508836f0502065c3a6897d0192022c0878143005500563e6800705e2009c557804f0cda23cc373893507d2010c001809d1e420eec0cc853f002a16ac335848506e625f405881ff01e100de1b7802c805705a4331402780560134003804316ae2d4407b805705b5008e1f48b57169e2abc30984d080431b9c5ab80190042075c5a8800500a2155c49f894909a1008605d8b510462001c14b817116ae16fc2ab854f051624fc03d842d06de02ac0f980470a06142413f87008037012c07c4015926a24fc4a48b510476009c00d84bf128e00545ab83e90042001c0454021814e008200fc6770c6e1a6c00f804b00a900860708021045e145c31e40158b820fa40038043003a1b9c11d85af07720edc50889fd12fe03241e58045028601dc0cd81cb09c6138400a808b05b200e4071401b80323a4c062801b0dc60fa400d80bb16a2096c6ef8f63068e1b9c11d8dc9003218345ab8f7506de033c0fc83d9005a342c3368d8f05a217ac37c810511e601bc2458463148e0eb408a85b3079615e477184210d5a10a4058869b027a3bdc2008022804f0fa40038043093a0e2420a84b1076e008428b83df06de2d5a002c019000e001409c401f887215fc0d8401996ae007c00c82cd0911007e5a78b550092283c04e801f097e2d545a789fd128a251c4be80a8803f00645a7810300762d5418e89450196251c0544019813a01741a38d0b00fa2d3c08180271dc60a64118800701222d5455782f1003e149c2d5847502ee3bdc1158b4f16aa001c08180910f820bc42938f7506ba35ec0b58dc901aa042c2ce893f1d4e10f47908f630956051400c8d8f00ca1a940e381a107de0cc4025803700a6232c127806280bb2d5403e8b4f0462) (ReplayFast.packedGroup 3 0x3b8c49f8ea700ea002c0048405000202e45ab836f0b7a2d5425e800d0cd206b2006c6cf013a000449a8003127e3a9c03a8009080a3b8c05d8dc9000a0aec1a38e9301722d5c7b185bd1eea382c77b8b551e422d3c6bd87b702d603cc2ce801f11f20c3434481ad146228943a28949008217ac02f88208017342c168859d0cee18dc34d805b009603bc30484b50035002649f8001126a04fc5ab836f0b7a08e400382f116aa02ec004846309b208bc0f9803d00160c7422b800d16ae0dbc15282a6801b342c0068ee3002a129421a868a801b000c04e89351d4e01d405d8dc9000a0aec1a38e931ec63dd47058ef716aa)) (q (ReplayFast.packedGroup 2 0x342c300836f0a960e2c085815f0a6e167449a893f0cee3a4c75380df0c6e0d1c13f85390d360254158805b16a237746c7801b009600c43528011003213ec22580bf1eea0cd405080171f0e12cc53f850d0842060c1e340018006382c77b8b55013a02ec6e48f211eea3d8c49a8e93068e001415d8009080a) (q (ReplayFast.packedGroup 1 0x5dc0038ef716aa027405d8dc91e42000c70580b305e208e400085f31ec635ec0b580d516ae133c09380e70066035c0688ee3083a023405b85490b4e) (ReplayFast.packedGroup 0 0x13a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400820080000008000a0000000000800100080a0000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400820080000008000a0000000000800100080a0000820100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400820080000008000a0000000000800100080a0000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 77, 79, 87, 100, 115, 157, 159, 175, 203, 213, 219, 230, 235, 250] 0x40008400820080000008000a0000000000800100080a0000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j7.mp hpred)
