import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x15222414809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11f88e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2ec4e89b)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe0dba372)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1bc3582f) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1161ed)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd4da2246)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5563234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x149862))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b43582d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe65c5388)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca12422843) (leaf 0xea1cc32863)) (.fork (leaf 0x15229c52889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2744a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb035e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da39462865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x4f01e)) (.fork (leaf 0x17e2844f81f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf45e1258)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x120890)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe3dc024e)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021c437851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3ac738af)) (.fork (leaf 0x13a2644a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb956b236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf05d9256)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12223c46889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb155b2b4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1298a2)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdedb624c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11e88c)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf8dea25a)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2444688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16625c49883) (leaf 0x141852))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11b806)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xee5d53a8)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43284d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1941a825)) (.fork (leaf 0x16629c51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10d18f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcf597242)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744d88d) (leaf 0x14785e))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe75c738c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc31853) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a452889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdcdb2362)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc05792f0)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12d8aa)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcb58f240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x128820)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12581a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3d877) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5)) (.fork (leaf 0x14227c4b81f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc35867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e43b875) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb355f2bc)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2b45282d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x111197) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb836e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc3d802fe)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14620c11803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfadee25c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc6d8623e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12789e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae34c63897)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x10e1a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd5da4246)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x112a23)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xeddd4254)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b43284d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7a0d416825)) (.fork (leaf 0x14e29451883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xce595242)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d432835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe6dc638a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61dc39863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239434865)) (.fork (leaf 0x1d22a453889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b1360)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbf57723a)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5702e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf55e3258)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35469855)) (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xca58d240)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe45c124e)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436851) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d83d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba56d236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xf15db256)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16224447889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x105177) (leaf 0x138840))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb255d2b8)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e895) (leaf 0x148860))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe9dcc252)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x10d197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b736c)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc357f23c)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4781f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12e82c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23a473869)) (.fork (leaf 0x15a2744888d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc8589310)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe35bf24e)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x10a16f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a62cc49883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124898)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8569236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12b826)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea35462855)) (.fork (leaf 0xda1942682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xde19c17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11318f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x122894)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe7dc838e)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdd5b3364)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc157b2f4)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf7de825a)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xda1ac3282d) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21d432835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac678cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe5dc4250)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61d439863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd219c32863)) (.fork (leaf 0x10d1a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa2744c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdb5af24a)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3785f) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x7)) (.fork (leaf 0x14227c4781f) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x123896)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e43a869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4561234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee35c5b897)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e638c59873)) (.fork (leaf 0x115197) (leaf 0x144858))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe05b9370)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc4d82302)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x19222424809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x13623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc658523e)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17e2ec4f89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12781e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a22c448889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd55a3246)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5d64234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xed5d3254)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19e27c4780f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1942a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe6dc6250)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439853) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee1cc33863)) (.fork (leaf 0x1622a453889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x114a27)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b124a)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da39452865)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d88a)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x5602c)) (.fork (leaf 0x1be2844f81f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf4de2258)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23a473869)) (.fork (leaf 0x19e2444788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc9d8c240)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe3dc037e)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c437831) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2644a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb9d6c236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf0dda256)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce394718a3)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb1d5c2b6)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe95cb252)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdf5b724c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc2d7e23c)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf95eb25a)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2744688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc7d8830e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de39c578a7)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10616f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a626c49883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x124818)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb7d68236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xeedd63aa)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ea35462895)) (.fork (leaf 0xfa1b43282d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c62cc51883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x11218f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x122814)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc33837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de3ac738e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xda19431825) (leaf 0xe7dc8250)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f44087d)) (.fork (leaf 0x1722c454889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc0d7a2f2)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x610a212422843084)) (.fork (leaf 0x13e26c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf75e725a)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcbd9031e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1288a0)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0x20238440861)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12589a)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x85)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12c828)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224446889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x123816)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11a804)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2844e81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252)) (leaf 0x1be344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be35c4f897)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x114197) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe05b924c)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc4581300)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfb5ef25c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x109151) (leaf 0xc758723e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da394568a5)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe25bd24e)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1de1bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625c49883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd5da4346)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6d66234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xee5d5254)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43282d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x16629451883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39837) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c728e3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744d895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe75c7250)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb224a)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbfd782ee)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x79072)) (.fork (leaf 0x1be27c4d897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf5de4258)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea35469855)) (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcad8e240)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be35c678c7)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe45c1380)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3a472865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbbd702de)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x15a29451825) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224447889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd259d338)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x106a0b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb2d5e2ba)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe618c29833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x110197) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12e8ac)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2744680d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120810)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe35bf37c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021c437869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd7da8248)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb8d6a236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12b8a6)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b43284d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xee19c1b827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11518f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x129822)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61cc31833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12681c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11e80c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf85e925a)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe65c5250)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1ac32863)) (.fork (leaf 0x1161a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3783f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x87)) (.fork (leaf 0x1be2fc5089f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16228448889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd45a1246)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021e434839) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4d62234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c4e89b)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e634c59873)) (.fork (leaf 0x13225c4a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe0dba24c)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11f80e)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfbdf025c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40345d5503f9fea2d5281ecff516a540ee7fa8b50a0733fd45a75037a0022cca7fdcffb164540d67fd8b209ffb3ff458a4ff19ffa2c4a803cb05200e3fc457b5033a00e2bca818c9db0ef540be4ed8642a05b277c2b9502b93be149a814c9d90121409e4da90258f2223c2811c35d069940864f286a114ea1a7a80fc64d0d3d4076352863b0d09406e308861313e5406607989e0a02f33843c98ce2a02b330c7e88cc4a02706944f2501193c203bc74e80f4a01f232c4668fc49fdb06243434ea7857e3a9c1634fe793c61a1453786829fd32cac2b08b2c9fef2ebc7e78bb09fe72f345e78fef8cb2054c4f24feb977a289c5df4ff997b63f5c5ee500b97362e645108b6ea00b2e0c06d8b84a01b40345ca8b83170a3ffc80690031fea2e548028b4516aa2d9c8068ff520022e548028b9716f62df45b78b6316a6402c5a14fff96b2287c5ad5005970a2e0c59d8a171679403680690051fea2d5c8018b491ffe2ce47fd8b291ff23fac7f78ff31fee3fa47f38e771cea2ae27f3cfe7158d3fa67f48ad49fef3fdc56f4ff39fe62bb27f7cfef15f93fae7f58b0c9ff33fe458d50059fea400c8008ffb1ffa2dac5b68b5916b62d545a28b4716762cf459a8b23162a40147f88fed15ea2bdc5788ae51e822b8a802cb0515fe2c040709004a01b3fd4801900116fe2e045b7900916ce2d545a3900b96662cac5088b2ca0132dbc5ac8a1b16b5401e8038ae11f962b8a803cfed15c940162f289e09feb2d2c7ea8b4ca00740047ff8b36a00340048018ff51fe23fb45838b0916022bd457b8af115ca3cfc57150039ffa2c5a800cffb16493ffe7ff8ffd1ff22c627ffcffb164d3ff65878fd316213fee58e8fcd163d3fe67f58ff516153fae7f78feb15f53fbe7f98fef15d53fce7fb8ff315b93fde7fb8ff91cea39cc55b4ff99fce2b127fbcfe915a53fd67f58ff115f13fae7f78feb15d13fbe7f98fef15b53fce7f98ff51ce639c455a4ff59fce2b0a7f9cfe915a13fc67f58fed15cd3fae7f78feb15b13fbe7f78ff11ce239bc5594ff19fce2b027f7cfe9159d3fb67f58ad71fda3fbc7368e6b155d3fbe7f38abc9fdb3fa45654feb9fd63fb47378e6d15613fb67f38abe9fd72b347f4c9dd15913f9e4ec8aba9fcb0024536800a9fc70024535800a9fc30024534800a9fbf0024533800a9fbb002452d800a9fb70024522800a9fb3001450180069faf001450080069fab00144ff80069fa700144fe80069fa300044fd80029f9f00044fc80029f9b00044fb80029f9700044fa80029f93277c4ed89ee9f8f27744ec89ec9f8b276c4ef89ea9f8727644ee89e89f8327540054fbf93a6002a7dec9cf00153eee4e3800a9f7325b40054fb792d6002a7dac96900153ece4b3800a9f6325940054faf9152002a7d6c8a700153eae3d380069f531e940034fa78f46001a7d2c7a1000d3e8e3cf80069f431e740034f9f8f36001a7cec799000d3e6e3cb80069f331e540034f978ee2000a7cac76f00053e4e3b680029f231dac0014f8f8ed2000a7c6c76700053e2e3b1800a9f131d840054f878ebe002a7c2c66d000d3e0e33580069f0319a40034f7f8cce001a7bec665000d3dee33180069ef319840034f778c56000a7bac62900053dce31380029ee318940014f6f8b12001a7b6c587000d3dae2c280069ed3160c0034f678b02001a7b2c57f000d3d8e2a680029ec3152c0014f5f8a92000a7aec54700053d6e2a180069eb315040034f578a7e001a7aac53d000d3d4e29d80069ea314e40034f4f8a6e001a7a6c535000d3d2e29980069e9314c40034f478a0a000a7a2c50300053d0e28080029e8313fc0014f3f89fa000a79ec00709f6001279dc00709f2001279cc00709ee001279bc00709ea001279ac00709e60012799c00709e20012798c00309de0002797c00309da0002796c00309d60002795c00309d20002794c00309ce0002793c00309ca0002792c00909c6002a791c4df00113c8626e80089e3f136c0044f1d89b2002278dc4d500113c6626980089e2f12fc0044f15897a0022789c4bb00113c4625c80089e1f11540044f0d88a60022785c45100113c2622780089e0f0e0c0044f0587020022781c37f00113c0614480049dff0a1c0024efd850a001277dc28300093be614080049def09fc0024ef584fa0012779c27b00093bc612e80009ddf096c0004eed84b20002775c25700013ba612980089dcf09440044ee5849e0022771c16300093b860b080049dbf057c0024edd82ba001276dc15b00093b660ac80049daf055c0024ed582aa0012769c12700013b4609280009d9f048c0004ecd82420002765c0af00093b2605680049d8f02ac0024ec581520012761c0a700093b0605280049d7f028c0024ebd8142001275dc07b00013ae603c80009d6f01dc0004eb580ea0002759c07300013ac603880009d5f01bc0004ead80d60012755c06900093aa603380049d4f01940024ea580c60012751c06100093a8602f80049d3f01740024e9d80b6001274dc05900093a6601580009d2f00a40004e95804e0002749c02500013a460028023000d3a3e0028021000d3a36002801f000d3a2e002801d000d3a26002801b000d3a1e0028019000d3a16000801700053a0e000801500053a060008013000539fe0008011000539f6000800f000539ee000800d0005) (ReplayFast.packedGroup 6 0x2d9281dd03b241e48447fd8ffd241a401a908cfe91661483e8fe8b40a41b48344f08aff0a462c02906caff231a2c02905ccb51fb632da904ccef1fb233c2903ccfd053633fa902d20513c236a41bc8daaa40b36a44508daaa40738342178e0ea2a7454c71c84991c6d454e8a989e6a06f39647f18e5aa40339847f28e62a07f40f45b4903f23fa400c5a2503da07a48047f49036a40347f45a151ff870e42ba8fecb3b22362cf28fdcb991736187c30c8fc8a3f334b46a08d431a6634d46938a531a3d47de043807ca3eb142c2e451f39f9247c67ea8fc6a3df279c40091a6a3db143434351eb8c9a1a728f3cfd10526479a8f4cfa91f91476e3f091daa3cf099412f51e592562a7449251e38ab61bda8f0c91511f5477e1b2855d0b9947766f683f11bdd476e3f38fc8a3b324dc49451d786c6472a8eac58f0a16141a8e9c8050aae153a8e8cfef22361c1410451cf93ca256485391cf0f1a47328e7d1910fa947368538fc4a3971ebc3da834ca393279434d91c51eb63f228e3c831154620e28e2c9e522d23dec34d51c386060be47e351c180760c0c16051bf839206328dec9e713022a8c4c451bb9f9a46e4040807ca3733af476081e8a36f3b2c76381e8a36b12144f351b393ce26d445f8980a36322dc45c8fc4a35f1a044f151ad93c217f48c191ab8c123f228cac215042e086c7e382f5232a27c28d4c1cd039e3f0a8d2c2c71d4e0f041dc8eff2349469e4c988af1315469676e8fc6a3471cdc11e89e29de73bcc7e351a1882e107c4f8519f8f22214a8cec36306ca173a8cdca1303d9466610b813703dd465e06b8733007a278a8cac41705ee0b1a8c9c1cf00f946463d687b31f89463e05b89e0a31b149402b89e4a31710741c883b8a3130f9c1f48fc6a30f0e941d18fc2a30b20dc54a8838a30727842fe8f670bf1460683282c0a2ff0e3c24550c590a64314424517d842e084276ac209041e3b548bdc2191f8d45e649d826f057d45de4af9168a2eb186c30e89f2a2e7241448088ff12063f2430a91718c2e27ca8b7cded120e37ba8b6c86910d63f228b5c1e9141e07b28b4c69913c9459e1f48139077d4596836883304e240c28b1cc6d045231ba8b0c6210c4627ca8afc5570b91457636086bd13e5456e35f86c513e542ee40990baa2b31b7c38e5157a1ce1c8a8aad10511f5452e399914aa2a738dc4cc8e38a2a31a7c538869ca29f1ccc38e514d90c621847e4514b8b2245263a7871ea28f242448789f2a28b23a44265143918623047e25141984630e289fcc6d043a31ba89ec9b5101644ee3c7913990a629ec426513781ee278289ac38f218144ce4298a7d10a13e3e3c58f8f10a144c61fb89f0a137279486b8a2d213544be47a8a9911f144b631a862ca257194c47851299c423f7c71150d3a1a6257c3c889b5212e42fc47d86530c9a436c42990c59ed64312893cded1bde245448b8fc8a24b278412380f8a24703e44f051219126428288fc9e1142a03ca88ec34f14aa0d2a88dc09f0ae2278288ccd571ad1445e6da8fdd1b6d44267219108a22b125c2415113a10a2132888ca57090d443e1c78480a21b1e347c888f6a217201c407834aa1d743ac7265109a1d6392a883c90111fe27ca882c9b1135227ca881c38921b144062448a3d08fd43fe2ff8a710c0143f64f186811efe19fa87dc8f3155a23da876c9b521d943e62c6854ea1ef1b3c31650f58936121286cc9e709564302868c959124d434e8698791136a434486c50f38d0243c635386ab13e543be6f683eb1bdd43b63c88848a1d7391c7f08e48a1d329641a950e5a1ca2782871c9e10a42438a873c6e10dbe3f1286dc80d21b543962fc8a7f0bf5438e4f0874f0b2217e2870c7330b22172286fc7330e9e164438f4f619ec23f1286ec8bf204d436e4058fc4a1b3194c4da87911f8a202c42450d78356279286ac67f13c5434e4af8791136a42fc868c80d1091433e3389020a19b26ac4d989f2a1971e2c3ea50c9877a292c1df50c193ce074486050c790a22a9442550c59f563f22861cc6d044231ba860c497090d42fe84b9026a17b1d3c38f50bb90223f1285cc6d913cd42de7f084c0a16b0e3c1ca902713cd42ce24189e6a1630a441458fc2a15f0ee41e08edd07ce3f1a856c9e502a210f48095083853a420a855c8491f3a213a854c1450425429e4f286530d3142967e786330c59428e3c78848a143214454d884ea13f26d43fc8848a13b216c4d6884aa13706a44f250999fca256c4d889d6a12f231c4648fc4a12b1ed44a787d4a12726d44f35091895611fa847c887112227ca842c8592109423643c887713e5422e1b1834d21130c4c18a8fc2a10f41b441b908590ba3f22841c2951f854206255907f813a082283ec653119218b283dc9e50d422a2c34d507981fa03fc7e3507794821bda83ac9a7132e121a839c7f70ff63f12838c213145e083a837c37910b2214a836c8331f4620da835c30d06123f0a834c2972045419e188830f1f85419617182e91f8d418e7348e78a02b40546675061a02a333282fd0151995417680a8cc8a0b740546634ff99ff22f9a82ccff917c9415e7fc8be2a0ab3fe45f050539ff22f7a7f9cff317b141467f98bd6a09f3fcc5ea504d9fe62f4a825cff317a13fde7fb8bbaa0933fdc5dc50479fee2eda822cff71769410e7fb8bb2a083)) (q (ReplayFast.packedGroup 6 0x482666b9056a40f416c903920919aa405c6725209a41233ca903d2071a0140566529014a0c3328c830505f9942417a905cc9d20b9416e97f905b2416326c9138caaa417482c65c52ff990a4bf663892fb98b64be662392f7986e4bd66109043981a412e9798bf8a0a72e7c8fe52f3a4064bcc829904b17822e7482152f397d22faa901cb87206f2d745b8503995e240e2900caef2071418e8319201206e397a900d2011ccd418e8319203206e3972901d2011cc944a68948e1f24063852894d1291c5148369068e1d2406384a906d1291c4d40ce8198e1b24063842819d1291c493fc67f892051b653fc688b8dbea06b40d49028db0a06b445c6de4fe99fd248146d64fe9a22e36e2822d0451fd2405c6764fe9a41233ea822d2071a1141368269045202e33aa822d20919f141369038d06a09f413c826901719d141369048cf6a09f481c6825057a0ae413c80b8ce6a09f482467a5057a40e340a80ad01520ae489c6595057a4163302830d06120ae489c6585057a41632fa82fd05f20ae489c6575057a41632f282ed05d20ae489c6565057a41632ea82ad05520ae411c5e2904ea0ab2fa45f751fda3fa41548269045178547f65f48beca07340e48fe8fe9206a3fc4819920ca28b23ac8a24ef39fa20b1c7538ef304bd4bc675180ff1d56044416083650b9947568c88fc50a3a47527fac497094a3fd28cfc4ad233d464e7e6809d23254bbe7e78171029604a28f0c78723c14bb67e887ab0f1a1dca975cfcd0aaa153a8f5c9e50d4a47aa7f1cfe313a14ba67e6808500f94b9e7e7838d026604a2972c36323bd4b8e4f186a923d94b867e680b3013a01f28bbc04d13ca14948bb51d39f9a474a8cdc217026e466c8cc52df9f9647528dfc9e3007646fa96ecfcf225945ce7e69192a34f469c4f3517d828a45f28bac8ff120245d48b952db9fa209941c5825ea5b33f7443388aaa5af223c44e889b231e0d4a96ac04d13ca01444ac8698a5a73f944eb515f8b2a457a87ccfcd21f142d61c390b4a03b40744f152d1a07a1d6a83ecfcf20f94b3e21f8fe506e6133427052cd93c23aa474f80f8a597172c53b85d0a5933f5c1f48147035e04e40b252c793c606445128192a58b279c2438a590905447e88f9136a5873f5405852c18d36279295fc48713cd4af623f89e6a57712244f34fdb9fb61d9295cc69d13c94ade34f89e4a56b1a1c4f152b39fa21dca7efcfdf12dd3f867f089c8a5633f643d452af9fc6135a956cfd50b15426644a9098a05b446c81652ab9fde277c32d52a99fa2097a953cfd30a894a967ee88aaa5473f3c09452a19fba0e1294fcfd70cdd4a767e6807ca5373f2c01652999fae059294bcfdf08ad4a560d389e4a527065c4f152918322278a947cfd300d94a360c689e2a517064c4f15289832a278a943cfcf0c594a167ed8254a5071a0c4f152818d0a278a93fc67f13c549f67f189d0a4f726144f352799312279a93bcfe513ad49d64c089e6a4e7262c4f35271930e279a937c98313cd49b607889e0a4d703bc4f052698902279a933c5ff13c149967e6854ea4c7180c4f04fff8bf227827fdc60113c148462fe89e0a4833f942705047a08e49045d1900b17322e6c5d2860f170a2e245b9921116b2166c5ad5241a4823fec5c28b831ffe3fec5c1924124c648445ba8b5d207247f47f490351fe248348198aef140e2bc27ffcb6f16e63ffc908526396b202e45ad514d9afa45346bf52618e66456292fc18f13c5497615082a71f85496e4f389b70db246f292cc279213d495e06080bf1f854956398855f0b99494e3619084a4a31e4484f524f93ca05140d790d6a0531584814524d983a1ab460f524b883610bc4a8892aa4930e4c7e1524781ea278280fc9e50d4a407a922c9e520f647143548fc8a41b48345814ffb9ff62e328a9d1531c79490e8a98e3aa4833fec5c74fe99fd22cba8fed1fd167d48fe4a1892aa47b00ec75682c0a32b086410b8fc704d64654163523b852e0a6c4ac8922a47307ac51481eea46f385c4a98e18a46b04ec77181eca46734cc1758d34a3ef3f3418691f6a46331b43878c6ea45f35f442f8d7ea45b17dc0784ef7857e3bdc160522b8d6a07247e492299fb23f1a913cca9207a329a912cc7b18fa31b46378c6114863162911c34b14320d52910c74f0e35487e1638a0505853b367678ecd20254876844848aa31b463429189e0a43724dc8f2521986a2293c1a5521792b248568c88922a42709bc25183b8a00f216c42b89f2a0831fe43fe9091a122279a802c26b07ce0ef2804c26f092a0ee27fac7f9130d400e4dc89bb20030854108500d888605ac209503da07a09343a989e4a07b1d5c4f0503f8ade17e2880d10113cd3fde4f2865722d13fce09f916a9ff30e3c20d83b89fd73f2c283520fa41e3fac7fc8ff320922f2c7fb903f207a403480090031fea2eac5cc8bad16b240248028b5b1736169c596500596662d1c8028b5b16b22e6c5cc8b3b167a03642ea89e0a00b2d545a18b5316d22dec8028b90a07b40f45b1904120162dda81fd041201640fc5bd8b93201a2eb27f5cbe917e5483e6038c05241e2fd47f58bf6a41f41245e3905120b23ff65f48bf0a09341247fe8ffb1726483c81f8b7c9ffb2ea47fd8b8d17062e145d38b9b14462e627fdd20f16f22ddc8049211a0762d7a907d03b207a) (q (ReplayFast.packedGroup 6 0x51c64f08fc90a2e46b2a37c9e512b214849d9526793c2181c2b29266a8db00bc022929aa8d710f420954698f2223f2a32c26728c9519e4ac85210fa9519613b92a8a8c700d494d54619eb23d542e350e593c215bc872545f8d322792a2ecf9f11e1516e7708fc6a8b32794352864b204140ee81d8092a8af12ac245540b8132502a969c9b325a53dae3528fc8a8072124a0188531ed63f22a2ad11b0411514e6f3933f27da51466fb8df921de37746f0544f9f8a51363ba92b2a8970c0c15e54499bc237ca8fecc1d037a307a805d24d18164c0a824d049201647f2a23cd131a4d511660e86bb183d510e60e81b7183d51067ab91aea87f421489c90a10f12159c7e4543d977e04fc5de543b93ca193447c8f85256d50e642e8567109d50de6e88de0a86b1e247e45283811208b491c5415a82a27929fcd3f9250550ce82c9046a82727947fb8657282550c660e86b5183d50be44589f2a85b3114626542b827a079aa14c497091545b66be916d1afd509e09e83bea5a725549695425854a0a7c7e1542381364b0aa10c7d9152e1f6aa0fcc1d0d62307aa0ec0472529506e668827119a54fae1f293eaa833214c7b58848a82f18bc94354158cae25447fb94139e9a4adaa08d2871f89503e7e490850f0a2152a06cd751b0d502e03f929ca3933cdc7998f4f239150261ba89e0a80f014c9c7540584f24aa2a01c78510a63e9c3ee53ffa7fe421442754019e1227c29ffca7d0ad24f729fed27f1ea64a029fdc933127227ca9fcca85235d4fde4a88ff6a7eb37549f9cde51bed4fc61ba9222a7df1e444a787dca7db4c1c98290eb261241648849046a7d70f8c4f853e98e1a3f229f3c35114a20d329f2cc4d18c14f869f08a9727c714644ac87daa7c314644ac87d8a7bf156493253dda10a3f243c28852a7b7498c53d9210a7b32784303856724cd4f5e24d9268a7ab107480653d38ad649929e8c43508254f3e2af873b0b914f363998726a7973d647aa85caa7931fb43f489f2a3bf0d8c30391dea78f02ec05e8fc2a78b258422187d4a787108c01e82bea7830834515820ea77f3fac7e253bd92aa49da7d9cfb31f6e249a9ddc9e31dee4dec94853b993c6108c09e93b902de497a9dcc9e3084604f4132925f276f05b47e153b5a2ea4e8428692caa7671f543ec8f9b23914ec61c6838b1f854ebe098814d25454eb6098816725454eae4ac8922a7530b0452482c4a74f157430385cca74b22c44598fc4a72f22c49cb53a39dc20efa9d0c903120a3f229cfc16b229e278a9cec9e3036600ec963539b926e24ba9ccc297017a4dca9cbc77725d949261c89248a72b090c12489f0a72704f4216826f242629741db534fa69e25029c8c7470e561c7a9c7c031017a05a494d538d83b607647e1538b806a4de29c4c26725514e1e81e871aa70b09947e18133073207649c1c14b25454e061d0839f1f854dfe4f1842d027a4df69468a3124bd4dee0d781b31f8d4de6137842d057d4dde4f182390262497a9bac9e7132622d49375373806605cc94d53718b3a49929b7c2a905563f0a9b6c8bb117a3f129b5c8bb1f2f1e2c9594f939f263e5c47853698e5e1c8a819cdf120654d9e6e78de2a6cb373c6ef4fe99b8a36847f453639b0236429b0cd5d1ae54d7e6ae8d6ea6bb34e46a7535b9a1e348a904cd0f1a51482e9059208a6b331cc643535798e6323297bd2f518b94bfe6248c5ca0b731246315043a08630e2979d2f31829415e5fd8c14a0bb4bcc607530397f6303a980d3012606357a980d22726023542913d017244e34ea80bd207202e3492903d20720ba415c82d8cd8a40f481c688505da5fa417497f8c9ea5fb4bec97e8c88a5f74be497d8c74a5f34bd497c8c5ea5eb4bd497b8c4aa5eb410c97a8c3aa087412c8218c24a0974bcc8258c10a5e7414c9798bfca6ab39f473d8fcb009e42c401651f386061f943f782f923e548ae35881c124554d4e3a7859f0e3543de4598fcf0ca618e487b512d9f9e22f436f912ca6a322942be534f914a1e029a6c8a50a5d4d2e4b1852ca69327142bc5347939a15da9a2c9cb0ef94d0e4e58644a683272c3f9515386fa0c1a81bc37d0129480e25b84b4a077134408f5049a09240ea8fed049171247f49018ba0a0a741248299037171544a68949152a61744a49855307a60e4c2a99fcdeb1bf94cf66f48dfca67737ac6fd53399bd237ea99bcdcb1bb54cd66e58dd8a66736647f853319af63632997cd791b194cb66bd8d8aa65735e46c553299aae35aa993cd591ad14c966978d44a64734c46a253219a62351a98fd0451a3540566499014a63b325480a531b98d631fa98ccc6918fd4c5e6358c80a62b310462a53139886315a907d20f18614c469078c2ea0772e248295049a09240ec5b0504996ba2dd2831ce5120c5411e7279062a0a3394472a50599c9e3952987d30f18313ff69878c16a41f4c3c9078c1aa0ab41545ff530fa61e3ff482c9051208e41245e4530fa0aa300a986d0551801418e7299062a1d7391487551539c6a454a985ce3322a5490e7189242a61338bc92151299c1644a2983ce0922514836703920ca60b381490650339c0640ca902ce0120653fc66d38ff0a06b369481a51179b46445c9028daea22f445c6dd53039a9a4c0669b92279a42405e9038d0ca08b337c822504d99ba4132827ccdb209d) (ReplayFast.packedGroup 6 0x3ca43649482a26f27849238a0b226d56eea4b9334ab7345eca9255b79a16344aadac0b502d251f2ad9d58d2b2227c2ad8d04b20864504a218c089d8327849238a0d22453af675e8ec103d556be456894f2735445e6c194efa9de364c88b55ad9d1e3a1c38f871d207a2a4404d8ed4ab57567438d55a99d1e3a1c8bd809b2781456e60e915b183d569e60e81bf183d5696085860f13c1568e7638ecb03d556867618ec903d5567e2e68a6f0b9d3dae3548f6aa4a7307460f944524a5567636b86d51f89566e7c28fc8a8473a3c7468e8722f6508aab9d11b2ae556665cd8b99021652d44f055879d86561aacbc74b13c156564d0927ca347468cac9c71f15221c72ac8cd33060234d2ac7d1b10eee4acaac6cd3505fa34ca81ccd3314a634d29b1d3632071562e3a48722ab1337346e855879d9207a2ac2c5a50b46450aac1c8c31245560644b887b10e942563c89094a527278c9498a09251155fe38d8a810e4555f64a888c3125540964a79024aaf7254449155799dfa3f1a762c1e71d8a07b2abbcc6118ed55d698293f5a9da4fd2861c037036606628b1d163218627c2a11d079284545ee10b917aaae7086496155718616126c245556f93ca1a9432592b6aadb251c4ab9006aad7279c25581d1258955a601982bea3ff128c13691feaacf22bc9d088f8a1ff43fc4f05565936a469aab1c51f2ac3142c7f551319bda37bc8ee9130a9b331b4a6c8c6eaabf0b0c52382c0aa2b425ca8a555d88364602a9dc41b2a75556e05980b51f8555661fc8fc7122a54b2aabcef7247a3f1aaaacd871bee36546f290352aa753b46ea55518aba3f22aa7c5a50b463f12aa6d11b1091552e4478848aa931b64aa3c9b9131955162ab87771f89550e47d8a8b11e95506024911eaa7f1ccc09889e2aa7b1cc42af85c8aa774ea401c9194aa731cbc38e55378da6265c4c655358db226dc4c65181851e4602a99c2711ff154c641c8271026a0ee2a97c13503cd54b67e98fc8aa5709bc8d255298f1e4acaa93d4f50e461b64a92c211142a0832a91c89d10a5548611c81e6aa3f04d41dc4f0f9e0e3c3c4f8551d92be409aa8dc0391f8d546628590e6aa2f22bca8ac9b513194da63a493689d7f406475f926a9ec3133c8344f959e8e3e547b055139a3e34fc685935aaa232784923911f013601248c4550f936e49d29e8c41527a1543660e8c1f038207247e351ab8c0e46aa948c26f08360afa76cd25f1db24a42a85c9e1242229e47fd550983ce3b6c0f5550784d20b1aa82c5212421540e080810313e154064f18641126e49fa887c9e7092a443aa7fc41b242553f61f3826b076d53ee31a8637092e3fe2a7cc1e103be0ee2a7bc49728ad53d681e87490421481e2d090bc9fd33f5c7e45333a8ea20d2a29c5990e3948de91b9452a0ab1644392543da87a302c4f289e317ee510c82a8c13184d4fb691b93eca92f525c9995039a072525c7f45033a46e40ca902d2372409445ea4b9116a61b50f4986520ba836482aa4cd43d283652649038d28a09f506c82752fba87a526497d8c8ca09b506c826531fa8364c7a7fed43d1ff953cea1e9054a5e75264a1e92f2a61f50f49875301a932506ca1e93011add405ea1e941b2932405a97bd43d29324bda97cd43d29324be2913d499287a506c9138d4ea0bb5264a1e905ca5fb50f4a4c92fca9e35264a1e92fb190d410ea1e94992085412ea1e94992095414ea1e949920a54126a1e949920914bd6a1e949925ea318a98ad31126294c4e9889312a60f48dc9835129a46e44a2985d2372615483691b920ca60b48dc9825337a0724cda99ad039266940d6a4b90349fe3525c6cd8ff0a9df40e46e354eda0723722a75c5950b2e3f12a74c4af08720ddc12584cd2481539e2ca8597201d53960a792a2a6a74d4c3a78fc50b3a1c6aa71cfc7231209b41dd4ea5a4be3a9494454e19f8e462413583baa9bf44fc63d54dd926224d44f954db93c23cdc28a91aca997278c971850d0d52532aa6cc7150e263f22a6bcfc927421e1c47b54d5a9524a844f854d38e9e1c9aa68c88324f9533e40188051f8953364f192b529972a1c8d754c9a52a28d486b54c793c600f411c937ea98b34cc8f98d34a8ef21eca3b54c380664ea2a60c52112be1f52a5fcc6d046631baa5ec6d90e4552ee14982991f8552e64f386d9137249d2a5bc569109952d65cd860f173152ce36c874b0e354db69b68fc50eee2392a58c9e30a161cec93f54afa93250f482591412086493460554ad916a49caa55c2c129530b9417389f0a94f223c43a54a584e20c8c2b08832a94702340478832a943022410c81eea93f26d4259549d8e3e1c8c2cf90e6a41f48dc6f39451267e4c2c9829495a1d64c248849494a9270d549f3829f278d526e44e888f22394c46a1e9311293630249009493241d526e7fe920ea403510c5fa50399b8223146e15499a93240e42879200a933278c90080412071525e6cf88851b39525672b9062a927415498754918876104aa47d24d17ed52364f18031083a522e09e925ea9133e6c7d388509f473e8c7cc8850a90f111c21e8926a90b1e0c959545da8ba23e29fbd3f713c9520e7e291430caa4292a40c04f28f951fe4f18fc50c664ff2a3ec03125353d067a08f3f1ffd51ee305860d13e551e613894778abe20caa3aca77107551ce7d38fa11069)))) (q (q (ReplayFast.packedGroup 6 0x3184b4c57039f323e94aa157018a42226c3ef56ffac0e34aab7ec55f10615bee151895f0536147ca1056f98ea227ca887c495071e443c51f92baaaeb57a4aba56f7aa06447aa13c41d284d3d8e7b18f5f10995bd653091b4ade71b3c3688fc4ade3419411694a8addf20c45508834addb04ec0f45053a0a64124a5a8b84add7125ca1356e98e661c7a7f0c90f2a863e747f05545a66655148c256e792a222b449456e58f6e4e6ab71c8f7153623e2b70c17102e64222b6fc36f06b60d3ab6ec16f02da4222b6dc9e7073655aab6ccea31d560b0a750cea11d360b0ab6bc26b200a28a41e0561586b25852b6acfc704da42bab69c7310e395b46369871cad9f34cc8e18d34ad9b417c63b8c8aad9734cc7f48d34ad933aa474f926cad8f53bc6e856c587124022b05d2092c155b0e32b88fcac67463416d87d4a0c304cc1dc52e7829e4b9a82fd30f20bd4056987931b18ce405463d931f191e4c9483091192c0e4cac69595bb1a824ce46aa963327d9482e987920aad834c3c830531da61e4c72b5fd30f2029405e9879016a44f4c3c91355818b265602b5ec74f25815aee924841b08255ae66ee941b1bca48dc99f8dd127da37348b78df6a3970c2c1ae91caad6f0304026929aa7eb12b4812527b93ce265c3fc927aa64f344c69691f9264235549938d65265635d4add8d87267257a49fa93ecad6b279c4039274ad6727942909168ad6322e4aeb56af82760fa41df542d98f64894918942cad5b22e490d4f119e263c441df56ab8946079ab54c42f119e23141dc56a7a0e240f438f55cb93ca1464ae556a5895a12ac47956a3938215b4b1b56a193ca193435792b6ad3f30743618c1ead3b2794290874f23895a6e69987ef1a695a6689f8c76ab374ff4acd9280ad2f124c95756958f625a4e28f87d4ad2323c455388f2ad1f1b1c9b4568d8a325a2e3f787d6ad130f2c6ee56879be637d48b78dcd26c959566f68def122e5952b42c9932a2d5a0ea1c93dcad031cac39a89f2acff194c85f567d8a321aa4960567b9fb23f22b3cc08901ad59de06680cf057d59d6842961b0ad24282b39cff9083659b2b38c21703d959be0f681e92c0a15842e4566d9dba0f02a1ac56b1ffd5546aa89086ac8f1b64b2354238112508ab0ec8592c39559eab393a10c9a50d447d566ba7421e2447d4ec99d92083ab34c21b042a27c2b33ce851cfe4222b32c09b1d81598e7f78210a5d7158c9755661842e0524a92565f8e521d1439154499ba25122b2ed1c927c1596e32a9286a74f279c4079274ac1b583453793a6a5b3185c96c56598c2a186c893530f9932581464b5337a66e4c3cb2b8c12a61f4c3c6155657983a307c6058a39181159566f695591bdd594e7ab8fc8aca3079c77381e8ac9f07341ce94e4ac9b023411c81e72c9728ec0f2564992c210ec47c56478e921c6ab22c9e30e5e5402b21c94b0fd61f5aa40c16f290144d689a89e6ac8327940b59012ac7f16742cf8fc4ac7b06d40d889f0ac7722d4873898cac73155c932563790922a7c4254ebd913a223c1aa55a39f8e45ec04595a1ab42568c75e92c2ac6b0d741378ea6ac6735946fb96319aea37946c395e92aa558be5fb905713c6309c614944318124c0ab16c8ef1bb958ae1b28836ac530dd4a12911cac270a34b0950a39016428ab13c959125d58664f1850d2c3158964f186a50c7a4a02b11c893113a0d3ab10c65712a223c2b0fc0411fd558763bc9332ac3742147e4878910a558667a694ccac2f4644ab1561586c227c2b09c35d06a95846a67958eac1f04ec1db560d8aba181c2e750e593c2226c872560b9a7a48cca895317933a3f8298dd31b262e31b46378c65148631627b6c5cb1eda1722822c4a5132655aa827c9e512be429aa76c9e724de2a4c93954ab8b361c72a98d1852a6146868d094aaab8b57144f35497a92e53b27f8cff129d94cd67f89334a0bf417c8274ffd9ffa30aa99bd30f185953b6a769336a83753b46eb504da09a506c8228d1cac13413468c5607a09a345a81acd9720693fb62878fecac0b08f43a089e2a6db264c9b6558f9e5e563ab01c7b92af5443679888cb232209c49594f919f221e348868a8d11f5519614f830928c9574e79795d2aa8f1fe4aa355338eee54ca82ac74f20a952b6a5689e6a9b73cd4a6d5481816a5202b00c5910e8e182c90855ff883610bc8f2547384e2237409e84a507714dae405936aa6e31b442ac9370a75f059c9d753a3825e4e8a9b9c29d26e5520e7989482ab6b0134ada54758a364b7a7f4c7e523861fbc7f4555987f65562a64d4c913c94b4e44c92d29f4f3e847d3947528e557f63678633250d4e5e3ff9396a06309c48185057a61a415aafdc9e10136491aafcc7b90f6e3f12afbc9b524e557d6214842513e157ce4cb9270abe31b4c93755efa30e4aa2af6c1e52bd704f44f153cd8e921b649e655e99b2a40d2af3c52122d1579646288bf24d1578e4f28951238957863fd856b2141577e21892aea7134e247e155dd8a1e0afaaedc7f913cd57664f1850b2a01575e31c9286abab22fc4f355d39e561fdc3c7958eaba352a416355cf917e253c81350f98aae43e2ae6c8812549572e35492b8ab93268c93e55c78c8e505aae2d269253a5702aa3c9970d9a551aae1d4831f8957061cb83991f8556fe2848feaab7b0dd41ab54839e5a) (q (ReplayFast.packedGroup 6 0x41228a0d74d22814bd6ba6970725e94c56ba69314a6235d349888c4118ad43aebac90eaa2135d64884572faeae354a7ced74d187d563eba68c3caf6b5d5c6aa57c7af12100c1fe84072f8e3c2c21b8f092f6a2794bd993750dbe1b848c8958f1f395f1ebe3972f2f1204f4b0281d30dbe1b84bdd849707fa100c97357c7af1204f41fe8403117e5f1aac7cf2b0f1a563abe3d7c50772264c4da898caf77100c1fe8407129e0ee41e181ed03ce5f0c2b08321110a4644bdd57c5894a125c93757c3858e3a9c77f917aaf830854b0a8ea723295efe11a81b125115cbeb9785612f121c7409e840307fa101c4a7965125cd545eab1900e9e2f086410a97bcaca3074c24b97832f6625ec4be81e92ca2299478b82192f4e5ef621c91892c2a3a9ab97d789027a100c1fe92e7080e0ff4b9797732f1204f42018409080a253cbc197b313263bfcbbb97bd110a3a9c15f80352f72545abdec993116a0ff4203894f0b925ccc15f835d10662384bdb9516af7722d44c9892f11c220ca973c8bf136a49cc8d384a507715ee624b81d322f607b411a823b2f72422497397bb25455ee624583550952129cbdc57bb9fde4372bdccf0313e15ede36f86e1232224babcdd79b058d5ed6784840307fa04f41de572f858e2214bb9972f05855dde3d79776af6704f424b83c2af231cc492a979125955ec68a1865511e15ebea3087d6af5b226c28e87d4af573f3c8444fa1a8c242147e48fa110715ea64e088ad2f4f1e4447d52d58ca24b52bd2c04325354aee4f392bb147e49a2bd1c9c32c6d5e264f3840307fa10144a790d9226a04f424b978313860f0c45687912f115e864f0837506955e7e16b911eaf3b0d3450e8354af372214b9757998c9a2414b715797a6aa4222ae8d6152ba15e560e9871ca7d31c2c9f45793813649b2bc8d7332f1f221415f578d82664a8ab10c9c12c414d5601a80c126a95e2e7ab92b8af13241c47d57879e961f6abc2c0352d6d5e0e09e9781892e0ee2bbfc245020e57eabbec89b28cd5dee0a192a2aef3495c1a5577790f61664a5357758b321c9aa38c9e10b22226c9ec94709f3b3f14a75851f1f3a4efaa00c3bd28023c561dc8f1507795dce1b193c2a44f5d34bab9707202e4d74bad9226a92b5d649859494a6af5d34b838c4525f244fc9ab577193c604dc9498edf03d95dbeba6970720ba45049009042aedb2794290895925815dae9ab905eaed33fbc8b45767917e496abb2c6df119a4e9abb1c8bf12a224ba84dcf011dc63f1a74ece9d1d52426abb0d06527515d7e09592a2aebb10b415e56ab827a5aaabadd0391a3d5d6671f89c31c815d5e6a487fd1a954c4eba68c3f26255d3e6339224a813166c2c8940922393e767a18f3f2c3e10b4161574b82664e0ab9dc7f510f620daba6cc3303a630d2a6fcc5918ca537ab91c9e7092a0c2c9345485ae5252144f397232e9a3e6cb9d974b12a25d441468f9d062e074c3c4974eaeab00ec1605753a42216dc7f557519e52147cb89574f9e52279c24b926907320e5c28f91912e021f7c4f0889d24ae5c3a7cecf9d2e064ccab7ec35506ca5bf2ba6d74b1e5252144f3973b099e4644abd574bae065c8cb9d8f9d2e963f147ba895128b95d2e3fb9332ae93227491156f593ce5bd495e5747878228a41de56fba2f648e2b92cea91f8d5c9e6f98d711bc2360cb63508d86c65c52a42d7231f3a5c0c3fc9332ae475c8c4a8945d1eea5cec90b57238f12550cb919485099e1fe49395723ae46279aa42d4850f12550c7ce908d113a2874429880b13c21d3ca4e841b2e4e1cccb92508dae524234b818f9b2e761e24b7d835d06a95d1616982c6a11b203c1859272a90b5214407830b24e55216a4284cf0ff249caa42d72920d15bee14d96fb12be409c7ba8fc521b64acab9ed25713c142f685e89e0ae8700ec174955eae4f3cec79b9726a30300ec8c0573b9f3a5ceab94cf9d2e763e74b818f3b1e6e3cf4b9497432e7a1fd441d886d2c353f86aa98de4ae6b1eac3d88fc4ae7b5cf4b9a89e72e461e24aa157299eea2544a2e5743ae7a5c0cb9a89e71f3a5d0cb9a973d12a2517432b8f9d2e521bb43fa86e71fc2279c1c7841b1f3a5c0c79d8f371e7a5214aa7961b0f122244aa193a1122a242438f97310e8a4232ba1d6ef2e461e24aa157239e763cdc9d0891508365c8aba0d733057d4236846883aae53074c37186e5268e3cec3c487f52e215cf67ce973d2e765ca2b9fc36b2ad15cf64a88922a76f05bc9db5735ae6a106c217895112555cee3c48f62ae734d6490557379f3a1e24aa18853110e451ab9ad7350f12550aaaecfc700725572b9ac80724e63e7479d8f3727423e7c48a97352e620e3c4a889231ec65ca2b9ac8071f3a5c0c999573184de5cc2b99c50f0082278ab98c49507815cbe02085c8ae5b09bc163572ba6be4d8ab94c9512bf23dd4a2e5727a742245413784a3076d5c9609e89e29f373e6c7d49542ae471254137838f07815c86636822518dd5c7e622913f189a55dab8ec49703d95c6e09e971a9f570e3c24b94269f3b3e747d59542ae3708e4a5057198f12550c7d59138ae2f0dd405b834eae2b0dd405b8352add31664b745713a3225082b88d139205a2132b87c31706955c3609a92eeae175c1c4f08b83296a412ab84d17b0425414e829970796b2166c5ad5705989e) (ReplayFast.packedGroup 6 0x4e0aab1d1912ba6558ac1dd135092e12b41dc83c1234a04fc7f68fd525c643543528fc9123a4214c1d5619ac32155c2ae983f226a125c256926907720f0409f813525c642247e59143306a4214c1d8fc8ac335e24c1c89e5080a100c9eb89e707fa101c204894f306e44d424b8f1f095a49a41dc83c1027e04d409d92e32112454c48e9835210a20e4b818fc91faa46949728f670f222132c1fc9e3126e5894a6588ad1f921e24c14583b8f122454b818f9b2561558eab18fc4a7072134c20c9ad13e560d632689172dc5454e78489e513c649fc7f395dd0a1e1a941ac833105864a6c77f82d71d4211248f9844d22a60c12c1bc9e3126e532cc1b583993ce5e244f1840307fa101c204840528d6110cc1c9835110a577415f82c73082110c1fe8403080e1024202946b0f224f5c4f389e3129e24dc456983124fe04fc31a9383307660fcb0c968ab07f4214c14983d2142467c8c88f67220258ccc1f85d0b08344d424b83b92ce604fc09a8fed24fe60ec48f891d27de4fd47bd91f2b07f4e64844583da10a60a42b190a0b077221444e889b1d7a60344f080c1211160e622183fd0806101c204840528d61e449eb89e72f12278c4a785570aba60bc89a8497095a49a41dc83c1062a0c4c09f81351f863f2c8a193f511f647847be8fc92b36143448f92b51eb73d6c7a69420b05f1e444f18937115a60c4c1496190a1a4ff48d786351eb65c4ac14c9e71f924e84b0e982911f560d6bc489e307fa100c2038409080a51ac3c893d713ce253cc1a83fd0806101c204840528d61e444f3894f1242247c38e9441226a12b49fa88fb1eea3df48c890851ec560d6c1a89e3126e574c456982f306560d624b9269077204d484498352ad21722c1bc8ad306555a61b19568b06b5774287833105865adc94d89e1113658cac19d18530624212a20d44113c560c64f189050c7a5b8c7bd8fe6a8831434a2085d2b05f278cb0c850d27fa3faca6686351eae3f142ab85d2b05b22b49cd582b93c61aa428691aeb05312b425292beb04f074c38e5825888627944f183fd080e248448f927f2502143c35282c3210a0bac8328fd51f925c0c3c49823922a4ac2c10c5572bf1607e99595bab00b3024c0289e49ea33d442e6581d86e20d641a7581b91a24ccac0cc88510f60d32b10c7912c414b5696a8fc4b02f15b4b1c5815886e4e54b348212b00b4174c025813a10a15748c257a18b221664bd058118a3e3faac07c7f527fd6036442887b069d3e5e3bb8f96b0174834a4a57b9a6565ee4add9338b013228c4469106a86744a49219432b00f0754bf356858ff25a12c02d141291e5d32c01c89f24ed5dde3fa9776af73347c68a91f91a4e5ed4a898d652f71600610a8212aebf050cbaf57ff8eee1e3495957fdaf325feeb0e9550af9f1ddc41957f5929e57e4ba2888506ba5fd2b08c6df0dc24644873878d2c213e7e7cf97cead671ac435a8fc89fff27847ff8f752d65593e098964ea6d71ddc9b55267a4ce5e74a92836106b259a2bfcc9b5095649ca933c14f07be499abfbc9e10e9e51c2bb8d6050e665dc2933d2a924ad498e79d8f392356498c5399266afeb2784b0e97992aa2536e8d594db0a2a5fce53d9262afe3026c10957efabf2224c43a53b393ca14843a7889b22d24ecc7ba9190afdb144cadfd5bf1f895fae9d088fb225e1e1c3278fc8afd3446c10957b99aea5cbc6c38d612f713ffe4f0889b13ca14847ff8f5f2fab4644bea5741ac2a5d02bf3c13125455f964e09024afc75f842e78f491ea64b02bf0cf4b1eae4b02befc64f225d4f5e4f3830b27ad5f767ea8fc8afb7052494c57d9924249babebc13d264d56063d79580afab2794290889b230651babc7d78f0b995d16ba28354af4b00bcbd257d39e96171abe8c90d122627cabd8d7b11f895f3e3ed8a730fb95f361e283c0af972a7c41857c98fca3f22a4cc79129315a4eb499142af772e64acc96d91f8d50ce87591092865526644d856f138258daad8cf5927c55c1e28f961ead0f37746f09686af7335c4af48d832aa653bc6f28dd11bee37849858df321d64834a199309a6124422b28cf032c2a0b1a781cf0b1e055ece78597b29e0758544f88f0306a95eceb0a89f11e060d3a973c9e7091a129c95f5069891a12444f857c7894a26941dc578987fa100cbc4813d264e5f1c3fc85950b2e41a43699514a0d30ff42019789027a4c9cbe387f90b2a165ca8a90690ac25e241fe8403027a1fe4973840307fa101c4a797b31e125942834d78907fa100c09e87f925ce0ff42019789027a4c9c83497c70b2e439c20384050ff21664204894f092e5ecc18595331e1220cc44282c71d4e0afc77f80352f7141a6bc497c70b2e439c203859b080a1fe42cc813d08060ff41a69069110a20cc3bb978325cd4c9e252899307715f1ebe387312f121b4c38e5759ac0a1c72be3d7890ff25f1ababd7572eb24c9ab5cd7592d715d36ba697072b614056bab9759202948debac9236a41f5d6490754afae9a5c1ca5753edaeb24fb29aed75726b94c3eba69707261e526297dd7072e9a4bea994d75726514466bab9118a5e75c1c9795301aeae5c1cba6930f2601405eb83974d202d4bdeb83974d25ed4be6b83974d25f14176b83905ca5fb5c1cba692fca9e35c1cba694f0a0875c1cba69042a0975c1c8255049ae0e))) (q (ReplayFast.packedGroup 6 0x278a78bc9e11e2e5492a20c9e3126e58929a8d84d3072100c1fe8407081210144a7946b21ba1a4c38f584daf0260e43fc978913c6100c1fe8407081210144a789e5117e51ac22189b521ba1e447f788fb1efa61344f098492e8e24541fc94a7094a4d444bc871ca6a3496c9d397650dc24aac32f93512ace3ccca2088232e21559e8428fc9109a3f547b392e52349529e4da92732a6a11b418595252aa260567e9917aaf035e04c0a5741abba1722bc0d7890e66278ac0ac94f302a2794bc09839117e0ff42018405080e5e24ba091a72e8e60d44da89e30ff2529cb399327027e04d497190852ace04fc4da87f92e8a0d8c78a89e106ea0d2c92b871f280a4aa447882cd0d163fb41615567b09a27843c891e12f3a2134ab38fc89e2b5c64b068fc8ace760e445f89b50ff249caa53d8390ff2529a8d3c9b50ff2469abc0d78913c660544f2974130721fe420183fd080e10144a784330872529cbc0967325c660ac35495cb0a3204fc48e92c11fde4c9c1dc83bd1e2a53b481e849f078a4004b285673ae826054c1c87f9294e101420383fd2f125e04b3989e50806499c80184a5264e0f0409a83c5078e4aa4b4189e12f3a495cbe08f790695400ec0a89e5080a101cbc4983908765e04ba087f9294e59cc9339085129e49c4801914b13c5400e4f0979d06ba5e1caa8883b0aae3e9c3ba975121cd3de644e93fead07226cb415267b0721fe4a53840307fa101c20289b90962499cbc4914b13c5499e4f0979d25025f0621c843308060ff42038a2907820f941e483612f825492940c43908660ee41de8f15093e0f24be09524ace743bc6e68d8f0876347c21c84332f122fd4a79933726263e746048c1313c627949268c272b1e314c98d8e2b245e60e43fc8d6d08060ff42038409080a3ce47eb86a52ce627944f186a5137212c494089e12f3a499c4f289e30d4a253c09f8f7907720ef478a92b7093e0f2481e90032ca1499e95a850f06c20d64933966906965494b53814f07be027407392a92f9959ceb3984a5132e4c9c1e08c45027e3fb4b4483c507ce313416197bb2e9e342c15f931d06ba0d8c98f8d5b16de5b949ab914b13c94d5e5c292f525f231e464893572d82417cb038d131a5647e469393212f6a44646b2932b1aea56ec6c393392bd2554c6f28df7292a48346f98de11ba253bc6c18d711ac25cbc69e8d352b5a3fa2b39c9e513c61a9421c840307fa101c2048405129e5b94b3989e5027e3de41dc83bd256e127c1e283c9078e40f495192a924ae0d2c1b8874920025002b39cfe7123a49cab72c9e513c6452c4f057cda5363f0a940c9e52296278abc0c7f9294e278c4f289372c4a532c4c997fb06ba5e748a589e0b02b5d04c1c87f92f12278c20183fd080e1024202894f117e51ac22084430e6626d4a5390dd0f223fbc47d8f7d309a2784bce925b309249cc25283c107ee0d841ac98152236026c426885d2ab15d06bc489e30e665e244f1974113ca60e43fc840307fa101c202894f2f0260e420484050806101c1fe9491136a22fcbc4974113ca1fe44a7928106ea5f34ba089e5129e60e420484050806101c1fe9491117e5e244f189b50ff25b9424b83b9078259cc09f983525c66094bb18875126624e444888872e52263c4bc9774ae5326d44c697291f9255447ea94d2af9b1c744bc94852f9a532cb0997fcaf9b125c1dc83c1027e60d497196132aa15e06a5397812f9a278c3fc89372c4a532c4c997fb095655c2be6c4972f9a50a2bc0d0dd117e26d43c8864d309a2784bce9781136a278c3fc9848af03125c1dc83c1027e47849718fc9210a559c42657f5a03e27947e485152489559e7b392e4aeeb27cc3a29774a9a70d74a9556e5917e60b44c996e50f7258ea940d83908121014201840707fa52444da88bf2f125d044f287f913c25c6494089e1117e278c4f2894f29a61d3c36f86e112f2407c8d5956713c21d3c4a797f53059559e24b83b9027e4b8c7e492e52e894a06c1c89b50ff222fcb8c978913c6100c1fe894f112621d4a1c891f1ed660ac9409567027e5e02ba0d78913c61cccc1c97410db21c72ba0d83907fa100c2038409080a51ac4da88bf088640944a7879111f63df47f787f92f12278cba0855d308e27841239849092e0f04c259558ae835e24c1c87f907fa100c2038409080a51ac4da8443294e22fc812894f0f2223ec7be8fef088210dca209085218a44e4426889d13c2446c91182470412084c2e484a7042a5d02c26c89b2872611ac25c2192fe16126c1689930f5a1eccb1d58478f22226cb0d850d0c12145c96587d70fde487aa53c7af294d60e6bc489e30e6660e2c22c91511e5610e3c387e50fad585e7939616ad17421485053838f1244e2bc3c9e3106e421c42b885b0a1a60ac2e989331272186cbf0875113e551064f1850d2882174c48f8f592f0d60f6b7996d2b053278c352863b256960e6c1c81d30e39558e8d592caa96f2174a5b58178dae605ac1dc9e7092e5f3495f5839880a100c4f39839062e125c95d5839880a100c86c9838ac33279c2028403092e4aeac1cd78930722794202840327ae279c1fe894f2c325e244f1983913ca101420193d713ce0ff420388852bba0afcc1d89e3110a57744a789372c4a532c45694cd24fe1a9c35586352ac61e44c14908511062204c1e85631132) (q (ReplayFast.packedGroup 6 0x1ccc4a793d723c224dcc1791531e66157442e84a530664afc78f980ca2a7165c2ca914313c624dcc17961d30623ccc2ae885d2aa220d42d687771fba49fa8f0c44307fa100c2038409080a51ac3c8844113c6279c399894f2e8e125c95f9269077212b418a8313027e04ec09a91e1204a23ec7e18f7d07f2454cb5b946d123e3fb47e38fd51eb63f2278fc89d233d5f6690189e703a25f64202920308060ff478f904530753c7e90189e7080a101cc26859b0b3216444f084032fb2129495f84ad1e3e4f5c2ca978913c6165c39983fd129e450c7f18f1313ce166c25292bf095a278c49b983f133626842ae9837301a43cc44e90d49e275d1c1dc8f091e2604fc9719085204a1e447f78657109a214c88d889d1e2e084cbc0834ea2a7278c93f91530a1e5ada86ac75124ed5f6690189e703a21014901840307fa4f5cbec90d530755f662028403240661349eb840713ce1654bc489e30b2e1ccc1fe894f22863f8cbec984d2f12278c39997fcafb3125c95f83b9095a04fc971908526665c0caa88fc9110a3f548d24fdd8c6a53aa86ad78913c6253cc2685970b2a46c449b892f0e66532ca2097fb0b5a4352bfec5970b2a450c4f1894f126e4e6cbfe85ad21ab435431a9190ad134b8caa857fda9965ff2879c9e3110216b487953139eae171aac5c2eb243d480ebc489e3240610f44f287332b165e244f19203087610f44f2984d29ce342c5fa94f3266e4c4c7ce8c0918264934613958f18a64c6c2c88b8520924c0c8a08c4f2e9e4c7498f8405080e16644f087f91b1e1ccc68f84390866100c1fe8c59227e5c1464896c12c0e34ac9908c831916417c68991f92f6a4ca4b44984d0ff2253cbc489e3240610f44f294e70b2a1ccc2cb893713264e6c3d68fdd23225f648ab92dd29f652f2b44cdcd2e8e43bcb4483c507923c5ca9381d303a21c8c715926f207a265c1058c4501364bfc8c493592c6a482c6ad8d6d245e5ee2a5ec68b1fcd480e3fc9203309a1fe42ca978913c61ccc2cb88bf129e1b64a5e89b72a6a4a043a1874d131e2644497893327f61e4485f900711125d1495986ff1f1d480e90181d303a246ca901c94f2f12278c9018441086e101cc26859113c21fe42ca859708060ff412388bf136a1e4485f984911f63fbcba38f7d07f23c5ca7682131fa6446c88952038ff2480c0e981d12365480e4a7978913c622fc4f28407309a166c202859113c21fe42cc85950e66165c20183fd136a1e4485f8fe3309223ec7f786532e8e0fdc48a94eb23223c241fc92b32406166c2c889e10ff21ccc21f82d905be0b74bd0921f058e0b0c88f980d294e5854287882b1e29480e9018f211e463c7cc06834b23a2529c40f884ca4075d1c78490bf1fde27944f187331e2e1124a93844b2406527c236849706960ee444e813f25c6434aac5c6d92b155e0612296149e2b044c2e35651825a5dea9ffc6d30e3960e68ae86b91f916136c2683fd080e22141638ea72f12278c44188813072100c4a792610e661c7438f81d30db21b8481e93ff232256bcba38eff2f86594481e894f1f82494488d8f1521b95946b2888bf0e661c743709261232224bc49993912f024414a2793faaca32784a76c8bf136a43743c88fef11f6084c1fd96d581363f1a78acfef0425513e489878d11f54e9e4d49272a7ff1ccc38e86e103a6498420183fd129e10f44f291912c2e452c80789e127365d1c8c483c52b595f064f28521209d5d164db97b0a50346448de865529f64a1abdec13525453f764a78921123e5edabc3cd33279234d2ab3c50d2ce7182496551a78f065132bc0c6df2f013c5e10d82151e2d5e0687393519f96475278bd6152f856136bc489e30e6661340e9871cb09b5e244f18733129e0ff42019789309a3c5cc1c88bf1fc626d49a897810ff2101c8d397472ce61294993813f25c61e448f09566ace7253c1fe97893072469c20188bf1fc626d43fc967308c60c2c1dc9787027e15749718fc9210a5c0c41d51a7917e1fe4a6589932ffa0c2c8d34fe3b06a5104ba34f17a6a25e244f1984d2f0260e43fc840307fa101c21984391e2e3f8c7ee97bd250212944c78991264e04fc97197452f824ffc4448a97113243c4ab393a712ea1b6c36e96172322513a9d3cfe7123a4e9abe0c3fd08065d1c1e483c5080e5494be097c2a5033f74bc0984d086610e4bc4983926a23c5c7f187f908060ff494092e3305604fc48e83b908c649ca940d78913c660e4c2693512f023c5c1fe8403086610e47f197471fba5ef41f487f9080e10149408a29026a3c5418496352daa495c7ea949b27b93c5684298390ff210ecbc489e3129e5e1caa8883b0aae3e9c3ba975124c23f12ba2c9790e3955be3289286a5035e244a783fd080660e421d8f17086610e47f190852e8e0f143fc840707724a0490984632f0e554441d92710aae3e9c3ba86db2ea23f12bded14b13c13f76bc0984d086610e4bc4983926a23c5c7f183fd08065d1c1e483e5078a101c4dc8fdd2a4a085410c97bc9fbb278c8a589e09fc760e4bc489e30ff20ff4203894f126e532c45a89932ff60c2c52a831b063a5774a80927f235e04fc31a86a70d56079c0f49273132624dc7f188b5219a3f74b34823f2736457c8c84f1793c6100c1fe8407129e5104ba38f170e9255ba78bc3c507920f942198f172296) (ReplayFast.packedGroup 6 0x4d769ad935d1ac564ee32496e31f024a1ac9cc9e703a26434c7b5937892e49a2c9acd612d7164ce13992a8ab7f53ac7a595beb2630274935592f9ada4caac96d90d2f0b0a64bc2592b810e464ac94c6552fc9649e0ec81db29756496c358df6a7bf15b49ef544b8076512ac88d9112de9648e05f96e5812e5b92acac8832b295ae671696b8b24305a40b38fc2a9e353c4905591f841e084c7f793f4a11b0a341b1908d323b2964b8b578582d25e12c8dc3f507e63f1aba2d7451bc1646639c872d220d61aec358decb22f177c3aa85d7200e42827bcd5bb1b0e3de2bc9c9e12b4a5e4ac8ac63f20ed5fc68bd97f0b2271ebc491591183b65702b08d6112d09643618a990cb21f1d243638726a1ab26f486a50e986ca43a4c06590da1125704a7d590b8e921b1c38d579baf360b0ab82cc772ed55dfebbf89e0b18f0c2cc6351719bda37bc4898def224e59644869170b197632cb824ea19d425b6488f4f1fa4323c7cb7a51f7813a47dac84cf552595641e47088df26655ae66bb96b8b0eb61d48bd56b99b0e57a47f896b9320b53bc6c18d6d1ae14ac684293a125623f22c81d0e72d094f86ad893e11eaa1742beac9e513c21d3cbea54db93c23cdca6d59019fb245eac7fd1d1214163f61859022a0bf1dd441c52fba5f6417ac7dceb303cd63e69d088fab1ef125cae09268af5b1e44bd658f59ac635b46b858f3a336126cad151ad8ace4ab287cc56b21f15fce4f091ab2fe646b2c78cf8511e550ae24b942aa7e74ce49f958efab824aeac76d5c12f0563ae42e8838b1d3450482d585f9ae2361cc2f51219e7244829acd2f7227e4d62c73c89d243163961859612b1c7146c8b458e1932249caa19d305240a50cac6dd19131b55fbe43d85932fdd637e9829242aba71edcae958dd935a5372958c7890ef24ac2c6dc7912ef950f6a1e958eac5f58bcac758d98e462a0c38e58d7a41261e2b97cd3f2e5d635681e8722b1a7164478958d18f661eb4b7958cf91024952c66c24527d5632ec5b8c76b19327946059443244d631e1ae8352a2132e6c0888b98a48744a490290eb248641448849062b18b1d1c39058c3894a125441958c1885612441b38241255d5d2e0b3974ab17f00f4216836329760b22c5ec73129d61c72c5dcb99220b044c88258b9ac723f129a5d34b0af562de9188c58b143628490558b59bda37bc89391f187f60fe48f84f9f8f0e3e7c47d58b392061e1c47d54fb82ce53eac58c24724d562be01a82c2b15b347c69358ab87f20f02c54d4ef2836499e6f2920f267e37446e6916f24cd61de495987730f9629e3d7987cb14b506c6f2502ba31a40aac51c7e505f2482cb5998a1b0b64d62b05d60b2e5d42fe36490beb13f0ef453083b6b13b57048f3589ba83e5312be4cd331a6a5a6cbe458998f1a5302b05cd0b2c15542e28b950ab12f53148a94f519ea21722aacc9172ab162565fb89e313ca302ca219872aa275cbc81c9512ab2f349cc3c5893b12602dcacb58938b361c6ac48d13f18ed623e25292c4a02b450480a4f9f9f523e7ac46cfd71f8d622e64796c0a7034e0488058898d8e1cc439057579c5a5d5aa4fc4c506c2527ab8ec13d2e39621e3a4959d2afd621601e91e0b1073f348c85881a36224aaabccead2af161fe613958eb0fb249c5548922b0f70b8ca83522ba456307ac3ccd3d2e5d406e80d93a0b0ef0a6c21791e0b0eb0bd4b345873a6064502c38c1d503ae3f0a80acc4f202961be6b08d70b0db28ec105586b9f1e37bac34d2572431619e36c957eb0bf57a46c1985ea7db350499597b52b76359499c8d7527d961960f48a2503d5618e8a08c4ead535aa4493586191c2237c419585fa9de5ae2c2ec74f2bcd616e8a092feb0b31d24abf86d50dae615e8a19216aecf5d9c4f352638aca498ac2ad2432211614ea6e892ab0a327948c8865322d15da6bb4820cb09f4bfcb9c584ba9de344c6c18d27308f35c4bbacd3d2e5e3582b59cc1d183e54347ea96b2a7db55549f657298e9255fabb1cfd923f5400eaa98e2d200560966b89116a803322c82f5357a282313c63056e581024a72be6d17b03e15a9e01d82e905853de6af493392aa6400e6f292679bee4c14a4a544f885e24aa882c11513e1445646288bf2229434e7628f8eaba30a34ae8549f84765a5a791c2c714120b12790d5c128513c5624b813d085a57041dc52fda5fa482aa53c8c5115a444e2169782a9db4ce4aa993f3a7e64fb2c24c3992b8252ecbc24f8f87f20fec7e3545993ca1d24a2c539b916a4e6aba2d3631ba559f6b3e89e4a17f1954aeb5281809a02d49b957b9ac7e3f14a93c51d1fd556d6ada9088a97b18c43249286a9f70764ba551578c9e245c47957fd847e0db4b4b57818ca657f2a8fc4972a3d43ce4d1899f13e560deb1f8f12b07f3f149b8c56b26e13c4e3a79221151e1c7a7f1d43f28723cdcbfa57d593c22794bea8521113650d2c1dc367255d3d6e45f89b52a6d60ce253848f257d454e9ad935cb05f3d148a14f999f4a3e6447b51219e6642142b39120a3c30d8c15f57898ef22392af8c9e7132e57c2bd6d1912f595f664f3830b221d5866636822718dd613632990a4b08b1e24c225203a406279cc2683172c31613690189e703a261342cb859507fa100c2038409080a5f644f2946b2286110c2cd920313ce16444f0978913c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c88d903d0425684e0429a1322364942d0ac2192ab9684e91c82132c0a40f4a4e5a118e6666e2d07c2192ab960061219800b41b046408d8fc6b4174acc8735a0993ce1c748de8597212d681e92b8352abe7279c36995f2b40b53bcc238d829ef3344c8fc8d2d1f3a4c846ba97b526623de2ab2c9e70ff25592d01c9f12cd208dc0f552cf895e09249675a01b1aa49aaa84c0cf2a1167fe39985910e3d67f6499892eb3f743bc6f959f9843e52a2cfbcfc720ca012c17059f586aa227485050ad848e42b2cf9c6ad035967c641c86f3107560fe839983eb39305ccce459c38546133cce159ef9fde1a4c80959ed8e5e1c8ab5dc231045e3f1ace1c497071e670c2218a49082605ccb5d81d72dc249a29d7c1d5275d67ae80599e9a40261facf3c7430e4567960dc94c8b3c714349658f57299967869da91750aba567a974c1d725d14fc615193f0b3bf125c1c784cf257567764d29478b3b705cc0b89088b3b357e443a59d786e60d3acead681235d568604495a0b3a71ebcad7501b91fe240480d59d1909244e442f9572b39f12ac0a88208b39b1cbcce5d6f30e39671e09d8fc6b38b3134abbd57728014036211900caffb107cbfe500ba0ae61fc805958ea07f1d2c81f5457a12e54a2775c13b22d63b8c1df566593c203f4b3259c1842e6702a0bc649282d670ebbb99c2b26327840b981711f86495cc9859c3871e670abbcc3752ef1670e26782a30886670cb708a490825670e26799c30546110c1ba979d00aa0d2c06080bf05620b8415b8eeb3392104ace1c9e133861ccc15184cf2f42559c0e88443092e515c4da87f927aa6714842943f227222743c48355338e3f22b5dc2652d7667260b88fc2b38f2214b0659c5917e1fe43998271149209bc209939f0e3e4e444bc87552666216c42b93fb21fa5344285900721ce250c485878f11f5670e1c799bf0546133c22199c3062a5b84b5d59c386c60a8c26799bf0ff2110c24b8a4904ca09ac2098171278e3f0c0e792e9285202640fb955d1eb6670609d916ab37f014c9cc59bd8da61cbccdc509ba1364fd2cddd271155a49baaebc9a50c72575c2af87311fde41dc10855fb93c203f4afd59b98e3a2a0c39159b786c652ec96b59b58e6266ce2cc871cb36331dcb60594b934a18e4ca596b0b2372e6c5cc8111323566be4628922b2375664c8d98bab35b23ec54688f6b1cf495c37f98e6b3572274b1b58e7b1ce58dacd4cf532595669e7628fc6b34b04447e359a38b226222cd0cd332b660ad4b4b599f922a47eaccecd412f6948c6b9c923132b95aa6b548922b3370d8cbce5999a9d66222c57c291315d5df63c5977ca55b1574956596da0d665b2831d0850d66401aa45c239291560ee24f983aa1d743ac8315997909e2a5c426599583a61b4c95e5993894a265c95d5991a502422ababd6072ead549e24b92baaae30744ab858bbb1762e6a97dc79111365302c5bd76b316e4beaa6dcf3529b53d067a09526b31f360c81a598d816e56f2c71c9e50e9e638acc5d6091a55662612292849fef3fdc4f2598782da5f9acc2c9b5095a43d2cc1d2572b7963ae2ae98eaa2c32e6c8b08b98ac9f05b4b274ff79fee3f12a10c5190fde50827fbc51f0e923fdacc0c5a50b46553c9d2997f8eee54a2cbec2972ee5411e252899324d15e9e4da97a6a0b3416482359638cae658acbdc64d11e565e636387490e4951c681e9470b147342cc3c972f1a6634d4c51935aafc35f847e45977a7ae298c87a5975a71e422a7cbc8b71f2d5976b2e89e4b2e7412498159719a823e72cb7c30b32db0d74bce596b813a4a7287ac30b21e956d605b95b5069965a6b9c9208b2ab476ccaa536b8f5a4daacb3d8792e5e5a6c9ad94d92e7143964f085210eb24392bcfc2d32f3d65966e98de11bf24c1489490eb20c6615490290ef1be5658e4e087912d2162466228c4d20b66242cb0cd771b0d657e60e81c5183d490e6f99242aad70e2424b956ab2bb311497c913f2e71656e09f989eb2b35e147e1908183b64202cabc9e10b363c4acaac61d254946c63639728a77b26fc9de5877b0fa61dc3d991b0b2a721744285875acd20becc3a5951894a4ccab78d6f1045652a2ca7ce8f01363b52840c2472101653679c8f332aa1652e37c86f6b02f1654c0b59498712444a915d22b1839651e6f689071bdd4ca68449218a09b145496052ad9f92421495657ed8b2e3c9cbf650e990f643a2931d26313c152f646186cf29794c7698e904cad7f5afc826531fa63a4c7a828d6bf263d43ae8759050a0b343ac82c57b5af6a4ca2ca2d7b51acd3e76bda8d649ffb3ff47ce5337a66e3e72b60cc912d81563e614958eb0a3253cc2857a18b365e828cbd605232d6386c7089e6ab032004ac057ff91625ffa7cbc7f71f2d60cec1989e6ac2f3ca4b0b54098b325022bb2d76513cd5efebdf89e2aea33c9cba8510fa21e279a9fac4ab27e95af6b5e89e4a21b3cbc88651ff9d1e3a2c8ff54fb873253eac60c4c5318142fe45990bea93f10c4a4f52d991024b627f6c13f1fd951961c59464ac0358044f0520b8daa22cc32a92dca05f04fc817509b9e5a3ca48a14ecb9d96426a9acd3592415650e1f983f520f165064f2851f0e924fdaaa0c9e101fe5502b50c9e50e8a5a82c9fc09d1f8564f604292e0ac5322244f957d1afa237ba8fbd1f72c51) (q (ReplayFast.packedGroup 6 0x1b84919841b2e8e4e44d0d871f1906452cd138c0b1706304cbb799eb312250048558ddd0eaa55946e689e7136a1fe46b68e2b117e6384939898f2fae4384a179a2517ea356c81a50ab88364b3c0a883e307a23c5c1085a0f93ce1fe48d95773b32a279c4da999533865dcc1b1841b243e0b8cd0791e10a1e3a9cd0490ab332a279c3fc91b2a50708dc94150ab83a6279c3fc9391117e638493984a5131e6704ad08ff32c0a1c7c93f92b50eaa247c49993fb200e222c89e90ab21ce17b47f55931ad3e62d2d26d9c12b4168e61f18f17079a0842c1dc419098e08fcc1d5521827a5482d04c59b332a279c2c889e100aa0dd4123926b0ff2446c4da8791109a1ccc2ca85973412425c8739273103e1eb49594fb193ce425c7d859bd910a5e72ccac38f0886133ccca838f099e4f54cde89e106ea125c02a9a390e6669340e999c302e605c4b70921d2f4249a44bc897f0dbe1b844be82472ff264c47e890e70a164b2cbc9841b33ca106c39988851eda253cbd391912b5e676acf2c355234a3bccc1694cd12a26792ccac41b0825676eaac9746b37b68e42c899c3337a106cbc8860708860e3cd2687332ace133c9ea84130e3e676c2ef85d70bb6665425696370f121e3c7e496f30c76142c7f5891f296166f61c78443099e66f4d1c8b6f20a64c3499b8c4518a20e3c26793d517ea402c6268c67244a4c4498d84970e661644ab394b5349a074cce1817302e2676c64195930e3e4874cef988b18b21d1c3a784ad095625fc36f86e1263a44fcb8f8c0b1ada3774a00922f344e58245c194af25fe5ce468a91f91a5a4c84bda932b1a1648cc20d9a172fde65146c791df1aea449c9c18d871e7a5114af492271fe263d499c8d8329de506c6f28df72066356c1ae95dd2ac64b2c4998939322d40ce5b794b5244e48bc6ee935f26c6374cb43920d225243acc2a903326ca37349b591d4b37b106c2095a3f899e4fc2cdfc13522d568e6d1c838f0886133c20d8412b4735b84d1c99c3349a66fcd1f99bd03a60e3c267849724d168e64f084cf347168fe2d0841b243e0b8c17482e5347e074c1c784972ffa692cb028a0f234659dc38f903d22f6670483292850fea224cce494052552674488d84ad1da9692e24b81d3349566fe0b8838f3386133cb709223083666fc8f382cb243d59b6b3683b8a5534aa4a0292592c6e12b40e890b2b4a7425cb2d5a4d871e110c2679a4d0836104ac6ac9e100aa635480c5a518f22427ad27c27507c169362679a4cb3671ccccd959efa07a67bad26d6e12f424e7ad25d9c10836487c17482e32b4160e68449778b3cb0514cf250aba872213c855885b10ae60e48035a49813a0822d23d11926556916447973510e9690e49e9594b483074c38e5a3f882e0b9c90f57fd89865ff2d1ec1d1094e086c1075a3b86c64224cc65a3986c65b84cc656bb85c60ba4b5d5a3784ea0b8c17059bf899e4f1ccdf5a3581324f02d19d17b05e259a2d18c16b26f606b2d17d4811f855bc69e3834ca50b074404c93c10952129c4f89395046e600408b819b25095aeeb5d96f0b45b12a41bd9240b4573dac351597f916265fad14d14b1815689e3c885f70be2427ad12d4452d3e456c445943ea1c320bc414835d2bba4382cfad871326d52de4e094b6a3bf21742b391df33e94e0e84293831f9166fe15199bf2115558e2c8873321fa1cccab1582dabf260b2d11c9e70da6265ccdd501ba422460c80d55a1a2f656847e359a593c25e4ccd257b7929e5edad10cfcb21cd687e0fa81fd03d93ec64da91bcae1b0734b865a159f8646a4b865a1393ce22fc92d5a198e666872851d17b023659a2d08c1ff03f245aace1d9c313ce1fe4d0888c5136a46f485199c313ce1fe4d0888c5343226d4b639272a14727841238055136a0e4c462826504e20dd492b926b223602749248fcb21ce54a43e690a2ad8f16444f389b50e661fe4b6399feb423670c4f387f93422670c4f387f934266864ce189e70e6666e42c8871f0ff225c4b635a13936a22fc9395a11b422074cb8689e1048e0154132837524ae49ac04e8fc31f96439c3c7910cb423279c3fc91b2a06b48bc5b79053261a4cdc6288c6518f64c4498c988b263a5824991911926564c0c8a092ff2e7234548fc8f9d1aea361c99a90351b0635c46b098791a164822b63c89b0f22494489c85d71036208c2e65035a06a554c6f2933f1bee52549068df32fde37846c796c6a85f37b46f79127121a50bca1c5a178ff261e444d92512d0648242f8944517066572d0ed4eb0e39556e0dc8fc6a0ff091c83f5a1ba07a67fad0cd9c313ce1fe44da95f304d6686446283af0762686c8de5a19b386099413589e70ff226d4af99a192e1a556cce189e70ff226d4d0e889b3386559452489e70ff226d4af98265337e46a42528eeb04d65c347e18085342e1644d088975132252cc9c88363342668547d85a1d917e49caaadc9e100aa091c940955b1f86027489280ff20f245ecce090a90db23fd2d0dc1d322d60d8cd075a1983a646cad07c217341d3ec691c96050e3e40f43aa82131fde1e4489c88f511e23ec48035a13a2361e4484f5a17b386279c3fc89b5342e12942c8889b3386279c3fc89b52be655941358265337e46a4b868fc314923bac1b19a12b42f22fc9395a13a966054404289b5342a48e4d0996052146) (ReplayFast.packedGroup 6 0x1fd4cc0591fa0e2647aa7bc1d129ed632ec6589e0b4fb3a0cd3e5043a0864bd2d29cf2934a55b1ece496c6b3f7410ccfd57b7917e5edacfad9f513cd63dec7b89e6a8af3cbca2b57ed9e565fb2bd6cf272f5960a6c1489e2a15b42b44f25a55b4aa2782af6c7312bd967de39999f6a07f40fc4f0500d851e40329efc7fb27bd43d687a89e6b2ef65dc4f350d592ba4352cb2d96531bd653679d994c9eb71fe47ad5ab7929e1122888c9e722224af293cc9e724f22a949375ab59316279a96dc28b25b5684e81e9a12ae1b0e4cb865407854a501ad21c73f348564f60e7993ca9030a9ca40556baad6279ac0bc7fb302d4dc63fd9370b5176a2c6be500ba01658bad59c35d271557deafb89e6b563133c14b996eb55f3a2c743950cb55b3a44746950cb55746a4b844eb9807a4dda76ad03d0e960822a2dc3bf28b64a22b55d6ab1daa568a758ceb11d726192d54d3a11f926a9e3c49542b54b04f4d525a9f80766a7a8fec55123f96a962169212b547439ca8a537da6fa278ad1cda3913cd6a8648688f8b53f0ba49d45873933626844f95a899fae6a22c02d80530e566eecdd89e6b53b26d4429527d8e7e49f2c6ed8dd11f56a6e36996d2b533128c133918ab52f3e3caa158cb86ea632ac05cdf31c56602ad4ac75125a56a4e04381cf03cd59067f79640b5233cecd445a8f842e06bc94c52c9842e4b22d46c13d0946592cb555a8184326a02d45c85f1afd59ae79d8f3712a259aad44c9e123563f242b38ffab45f05ac4f157718e665dc4d17545b9d4a516ad43d733058154064f1873b2a016a164f0837500aa3afa864c38727d64322957c4c7255d6a0e04581e8b503022c0f257ad929e5eb2d3fc4232abd69f692b96e4b4f70744b3481ecb4f31cc4b7999b8b40f0dd4d035a63917e698ad3bc94f2b0a644ad3ac71f151e1c6ad39c9e3047204f4a458a31251940ce8198926b4e367bcd37ca31252969b64e085692c6d69ae2cd859906a569a649b803d13c567aecf5962ea997278c39994caabdf57bc7e15a67911e26d43c8880728315cb620d972cab1338aca0d95652b12483a96dc27725b569960459864b4c7253c3d78922b0e730244f289e317ea4934c395a619f0a3e047f3512b9186254489551df915a477ac14c73b30515c064af9700a6034c049179362b4bf257cb48507d8dbe41f2902cfc704d642bacfdd2f528016156c2a98df26ce67ec9025a5d84ca3fe2d2dc88f21d95536aa69122b4b3223c8655a579b0a53bad2ac2472cc949667518e9b24d93b56b028733010e4edc752579ba43e5e6ac3ac217043261d417b82ff1f8d46062118e871d124602ce8c2ed2cd14aa68c687d4a50b16942d192eda12e3f1485d92ecb45f4e747e3525da4ba68bad25c41d20c142663a69098a3ab1d143a89006a6d708d40f659178ca65042ab1c23922f6568409b916aa31704f48c558df9bba374c6f096871bf2637abb9d77313cd40ce5558924a3bf254449558a99f3a35d46c3932b2bd23fc46b08d711b0662a2bf7c8c512a2248acf5d30d13ca302c60999eaa85b3134a6f8c672859685e7f786570411658e4af9962b3bf223c3d787910fa9489635681b913c952c62cd834ab3b709bc19259e584e220d2c65c9e11f86495c0278ebeafb73f1c8bd97da9d6f3ad475b834aaf734644bdc52f5a0a64c34609987f189e4bd4c659890b44b37dca4ad305292940d609e816d02de28cc83584a3206a05bc0b6906b0646099cd1293b6a06b0ee48c5924924ae64aad12d257232549963689264a85f279c24b838924d168d68d4917b346943867e794eab16f4be4c5b54f198b253c2be8d7d11bd942ae44d856710a962c64f0809d31615dbe0429520b44f0ddc1b8963cad8f3f0c9b796b6aab70e1c8c49426b42b4924d0a51fd8ac64992a86cc1d183e54344f1924d13ca47f4aad5a13a23617c493555edac0a1cccaf6550f93ce1b64a8759f793c6581409e925ea5230d749485a398db249d287dc1d30da66192a8cc9e7100e46cab5ac9e7136a5ad277ac89d0fa9522ea4589e2a91b278c11c948caf471e44bd152cf8f22226c3ea512f92e625dc8975a0b85465022d28c7ab2a9d613e6228c59227e613ac48d053261a304cc3f93032282624462292f9227e5daa939c89d06ea4f62ce1c59b0e3d59de9db8423082566561519994aee712ac8595995b32a279cbb987f93445682609d83e907755dcebb989e106ea66544f39a09048e01543fc9677136a1e44ce188c507220e4c8de927324ae49ac88d809d34a2213492487cd103e3f2cd0559c3b32a1cccce189e113ce091cab292cf08861e444da841b0ff20dd402a97471dea6654ab2841b13c20dd402a89e733860b8c17495189deb0b1c17082c3110a3bd428795190b925b64936911b109a22fc4119272aa331ccc4f082472e8e5c3438e871f2a323e3c7e381451dc2532434b869321f5546639989e11d7e5e4c92b92cb1fa25462967c41b06ea110c1c397472b261c741f183e707d2074c96781511e2e68e4838809b33ed59debb989e106ea66544f3824700aa670c05b90191d7e26d420d921f23c259dc83280c70276085c91c81e503a63fd2bb9d77334262314cca89e70ff226d4b639272b41f4fec8c8894f125d684ecca9a13227e3164bb98b6f20a64c34d0487332ace52d462289e733865594d0781d30dbe))) (q (ReplayFast.packedGroup 6 0xd8c14b8ef6b70b2794604924d36d16e0ea16988ab7030aec15c83b8b6ff270c2339274a1572174855585db0ba2792b3fd67f25d93da67b4902ca1234e348484edb93c604dc76d81ecab473a1c74795a2b00b601497f5b7d8e5a1ce44f95b7b92a224badbcc7cd1f5945568839154a99b278c28594ccad2b1e444af9694aa971e44aa553af87424eba991c49707124afa990d32126465d6c6955505aa0a2782b80c7912e016dde8299302b6df6dbc41c5b75adba68fadb9c56f36e3226c3025b6f84e25f1adb6c4c5099627c2865d3712322432a994d785265158f64f1949f2c794fb6b0393251a5644649f6544f92a2513ab4cd69928016dae9b79222b11b5664884988d23f56da6609987eb6cf52ecdb2c3632de16d8e1d38decaff31fe4bfc5b61abf2450cd925543918a0e6caa15b5f93c64df494681c12ed9541eaaf9507007663cabb4d3c12ed16d764e1961b0d4a41eadadc9b50ff22632865c89b219660fadacc74f0e495b5eb6b917ab6af1fd441d5b5591ea2aac4795b538e961c82d90c28f36416d464ac98a6b69f319463d52c382120ca49615b4d915a254447c55e792b2579ad72d69f35c96d2e45690bf2bad6b1e1eb9ac6ad872544b614ed5a74266b27fdc9371255406e80d89e0a42327849088ffb22363b52da4c29b051e61f276fd24d13c53b6e76d8edf25116d1e4e19274a303466c211918130f63f1ada2d7e70262687aacac7392b296d0e7a787dcb68322bcc5953e99f924fa42b48708b05b2544c165b3f93ca1934c715b3d86620b02aefc4a12bbd6cee0a593acb673605cbd851ad8aba46b2d9bc7af27555ad64f386df2d696cd64229542b1bb1cb4c8c98dd12556cce3208688b6631d3ca6d53dba7b62782d97d7332595600e4de8755129a600ad6adad513cd4a4e10b90a8ac7b58f49495b2d85c60ba4ad15a93b5265702d95c9512f316ca61cb91b2b64f46447d65671827659c2d92c9511245579eaf389e4b64704fc7f350cda19a4fec4a3892ab643106ca485b1fab326c76a2297632a1951ae20d946ab6374fec4955b19885e106c4955b17938626d495f53d3919a403c86d93d2b62b0dac01e9378b627106c2218412b6230b1c4429b10af1f6afcbc75b1185865ccc90f85cab61f106c9018412b61b0984c9951ad8c0e21748d65b0b8ff21ff4c9b5b09b1b6613636788c3309958e62b59638b60f279c45f95f6b60b3b14a2d552f892e54babbdc12f2ef56c0e24a900904de241c1e15b018f723faaa72c13529c93e0e3c889bd12b623ead6cc39b35b15f86b4e97e0ae6b5cd444787d49eff3dfc7c186f6b5ff108c1479742b5fb09b4c5554d9a52a05d48095967b0f2659c69a5619ac325362d7dc8bf03a2074cb5a518b84ca462ad7cc1351d0a61c424b8ec4a07f278444d903eb5ef157cbcd5af58e625bcc38e55ab8e9256aa75cceb913c56bce0b7829d28c56bc64e189b52de96bbe1c493eb077d5366a6c8fd32e423f1ad76c4a5092e2004cdd5aeb93ca1454354907ab2f7245ccbd57259dc25c92d74c1d122d56b7e20d895135bd67b636399ecb5cf5eb48a19ae0b5cb5114bee950cb5c722fc4a8892ab5c3253c8c88928b287650ca815adf885e24a2d6ec1d30da64242d6ac8b535a96b6e4f289592cf94fe64f18f6b27f1573643295ccb5b3108c1479490b5af0aacbd25ad5932a49e2d69c083012e4a72d68c2972ced6aae1d29088b59b3f0c924978ca59b06bc09c8198a9933beca135acf973666945cc534193ce12541c49772a557446c2b7820c9f7727944a8901eb59310bc20d9032a133144c7f5524f929e5e9a7dbd995201a278ab20c9b510916b2e403888f0f621694d658874a15b6ab4a624fad917e3ef64a78922ab5f0a3484a5acb8b4a1ec4d6582971e5221f43c8888f117e253c497842f350e463428f85130a3a27844f295af129e22fc4978fbd085e0a5c447816b1f5a110c0b590ad048e590486e4fada7de3eb47db924f100e52e436c90992a6a133c38d903d0e866b244f98fbb2f4d493e856824721ba5e9c9278f7d25563ea48f993410cb956be4f187b12b5e27944f08247117e6b2c4038fcb34b65c34d6790ad02a20e1c20894c9259a6b34a5c52cda59a0f44c3652cd93c25d1cb6b826524ae4b34d555acf900e253c45f8791111e26d486e97a71efa4312d66d08929ed61b6c368208a6834d043f85a878faa1f7c7f582eb350d6b2e45f894f12456b160e99ac4b593279421e946b358f0f6c8095967b0f2659c3f28d32b58b11ec93a4f978f5a3e5ab2cd6592fa15cf6b4888f312260efa73ece7f1cfa4634290973d28c5594e4e191349edb4b2c7b696529e0366544f150a793ca14844af90a69df33be478083b6b587581438f5ac1852e58d2948c29725216afeb9985d0b57b086cd5e538b853a4e2ad5ec3f3216d5cae913972ab577279c86d91b2ae9b05aca355805a0a66012d41c4a3350552bea57974d13c56826b578a49341164dec9b89e6adf3407cb5096f8b57358ac13882beb1bf3ccc79c90850ff220d2956cf3b1e663ce49564ff5892e3fd44f352f59f8a146c9df5a5ba236696a7fecffd183a4cdca798bf717ea28dc60f5891885e24faaebc6cf2bad5dc63989770b2971b24ca55527aa4e279ad1ace83346962dec5b9890b22f3ca4c8b5a3b851a68eacd2c60f3349678ecf189e2b303) (q (ReplayFast.packedGroup 6 0x446c928859b113a4862cd0c5a113c23a0c73d9871010a0c54970503993c20154c58563d9d0639ecc38976eb72711cc2c889e10b3602148c9523f926648fac28c5e70bca1f52bbec7ad275548a6acc9109245247eaaf1cee322d561566e68dd128a24c14894985521d5519e1f583c0b71f0fac1df55e7aa9e4a147e882712a3e3f0aa9fd53f28b5661e4f2895f1fed6b369db9acca0c7011c892553f9df60ee2c6bc1d1285162a62679a22a83b27940de89e5048e507289dc7f722755bbe41896ef110a0d528fbc27132f947e60968141074a4a8aa2bcf3121b6515acebc2a3099a675ac27c59b0e3d404e01f803d24fd4f6e4f0851b0e9e4f6ada1db430fa952ce2c894b2aa27544cc3c576b901e279abb9c9e7092e0e240e89772a0471ebc404887b10e941ae7408e7b20d6408a9add8792e5e5d6c9ad598d86c666329ddc02f1f856cb615b82b926f9568e1389404b68b3cbc7938f2d2a9e56aaa60ce832981541e0eb98712983099478a5a93915a47628ccc8ff1fbd4abe250823b06be4abac6ec297099e104a7bcd3c92abd42662849098b12b0e94bf354018dbe4882dc6c1d30b364882d9ac84736694506b3e8a892b9544464e189b522215b065cd8b992b321864b65571f93ce1fe4af9500b93c624dc7f35b8b862e1fe4934519ba336356cdc58b6f20a64c3499b93112016314c98d94df18b21cc4b8f96c1263a45044f39b8d19065004b04922f03a2253cc4a8dff1ada38b4b0284972e3a04f4ab58ec5043a079c6ee91ad0ac21e44c0196551a163de46e688ad23ca637447088df1102215c418519b8e6245044f3830b03a2581424d894f312a0d748cd919905366a4ca6081d1129e466426284cb0536126c46284651da64794217950730ea07b4c32952502fa021c7f782bf30ba098cda254c1aee642cc4e18791115a23ec46a91e4b527126cd52813d35666a4a8cdd14123360a6c4f3830b11360d24146992b0f2253044f294fb2975466e2168a8122821cc4dc5835d13ce0744b02849b2336568c4a7889b0e66541c8e19b2d2776253c3c8873103a2581424d919b2b46226ca8391c3365a1f5c2f797a2a7771e443eb85210bba132c26289e530ea091c9dd9865041e5ccc2b080e301d243a42e75b45af0a3f0a8ccd87d2332248ac4ac4cf13cd450639889e72c0a45044f29895071e125cbc29b44b12b6e2c5b79053261a4cdc988900b18a64c6ca6f8c590e625c7cb60931d227e31143999141312a4bfcbb59609264227948099b8d2c0a613ca7d89e6b09f37fc6ee8d6d13ce0744716922f2eee320cc278d1523f25ed48fb8d5b3152125cb8e813d1d8a08748d68d0b31ad47de44d89e703a20c2c9eb90f52f4617bcd4683970642495cbce91f7212945064f391412a7e6e2c5b79053261a4cdc988900b18a64c6ca6f8c590e625c7cb60931d2026320ca00960926426e3439c872d0e665814a7d9062aa7f1d3c0e883a52a7e661c7f795e6a2836e2c5b79053261a4cdc988900b18a64c6ca6f8c590e625c7cb60931d2026320ca009609264214843a7980311366e3439c872d0e66279cb0291412eee6e3c84496dd28ce5e14bb695e32efa6142a33c79111364d54a335b8f93ce0744dc789e703a264dc290894f1136279c0e883a3081a103c92b97792f3a0d2cdc9835901d603a407683770f666bccd1e991f230e3f348b991cf03be58f28a0cd6d13ce48bcbbb906322824eac14d978532de42246ad91191bfe37744f381d11c5a4794685842f2072344c68f91f91a4e62a4b8e96f526fe61e410a821b095266828a0c89b13ce0744462993721826434bd18fcb0ad6450a831c5210e9e578c853976d3006226c6b6977720c6578481c98daa027279c25581d1264569bed379012a0730dd481c8dff13ce63946ad922f22324cac68589e706ea63949178d5b051a07445fb8d1323f23e74b5c8d6130f24824c27971d312a086410e91ad245645049818c092f0a53ecc9c8e8330716e4e44d89e703a24b3c2f797a32de954fe0e8953f074a4bbadc8d08526656e3e4629936b1af5b2cc6b5b8daeee363a7bbc26b1f8d4ecebcc9084aefb418caf05b8b93ce16c4b0287330b8216ecbbb9b8b211a279adc5db8b298e2792da2c9e7099e074493492bf2dba6d148445197826e6ba2805d00b0e662fdadc4c2ef33a146664629aa4a6a3232c9a8500b8e62402c8cc89e70e6650f4dc4905316de41245c185c10b6216ecb029b8b816e278c1b19b8b12b2527c01e874f232e6dc488d85670ad664f40e8977d2eee3f3ca5d83533336037c07684cf0e36035cd1e93b31eee689c495991f085e077c9465b8b8e9e6dc42b5977d1f9e4224bc286532bcd5df6bdc91912ef96e26805905316de46644f3873306c60a340e89b88a38f03fc01b80d6a6a3403c4669350a32f14843ac9b72a333402ca7991990e6650f48cb8c09182661fca18941f13c6414c5b787310b8a16f4b0291c7011a6a328e3d085238e09c4cbe5b718a426dc28cbd0491706414c5b7829713c61cc43a7816b016e5814abf81d3370e0d8c01e8423232e02249dd5a49938626e4d245199a016414c5b785c10e6650f43a7957f0dc21b7c8cc5b89a016414c5b789e3007a53cca63971b275230241718c132a1a61fab8bc363051a5c5a8ccd7b91196485a8cbd605232e466483c567981fa59e2dc3c03d0846) (ReplayFast.packedGroup 6 0x1b7c391903d212e253c2679b270dbe47942178fad0f5a0a6c26284cb08be119c238847308ea1e444f087f92a6e5844dad907d13ca56e47e78047009a694c99383bf04ca3f0cd3e98aaab735534adc810d1d46043c755993b282e3a74d7789e302f64dfa755cfd31d563a8c84293a9109a0cbcd0955b9b4a60efcac398aba3123e3c9275a53827e04ecd2995a9240a3f1c927826b315541f6c8b813f371d442ed3185950b2e425c2c889e10b322a044da859b06ea442c267847108be41f42c8910b0b2e56e42cd89b50b2a133c22f928513ca27841ba8fc51f9e5e14c8194c120723f0a83ec9e3247e0a34c6387f9260641f48c68055129e279449589390f226de4d93912f209d41f684b828d13c20dd43fc888513c648fc83e89e106ea1fe4123926b22361e44dbc8848a0fb2794d718939223e41f43c89b7934d26a72897d1d5353969c64f2903d1fde69c2942cfc521ce425cd719917085e04fcc818791371d56e688584cf0b2a3cc4d9355358e92619a7f3c28d318d442e2cc859113c20dd42ca85970b360a3488597a108f2599c7f38055009e60e4a9a81351f9e3f143c789e5212e492c8869326aa6b16444f08599051a5e847f38055009211f4236859b06ea4c0c442940922166534a9a859113c23f9c02a8599051a5e84b33804f30723f3c4f2918d062a11f41ba859b221616542cb9097136a25444c6871922d23fbcd669b26aa6b278c8c685950b2e425c2c889e1136a253ca9a898d0e3245a49228fef1fb256e27f3da630b320a34bd0831508fa118c23c859b0b2227841ba9303110a50248858fe70b2a165c84b89b5223e3d6c942813d2b0e44bc7ad89e106ea447c09e95871e0a264ca64999710ba42147e9861f28b609ac8bd986526d640a481d811ca25f65344c690e72c2244ba942c5972c22698c1469409150216542cb90970b3216444f083750b36442c98188852f4211e4231911f13c641f423e846d1fce26d4942898d0dbe439c9a190850c3e14342e38821232254a29a1c78f131a1b7ca9a8f5b26665c4413887750aea516c7e493432b5240bc97189e4a25f1e3c886945aa50b27841ba911f110a5324ccb9b75a10a208c30f850d0b8d53264f09a132c91516eaff83c12db24624aac924ea0fb3f54ca698eb0aba18644c982710b8e5cccb1295ff0585589683282b32cd959264bc957e9fcf0a344da8fe70b2216542cb90972f425924b1289e120fa3cc4d93507da12e3f148738fcf282e4224bc289e2ac4b2794326895128d1592684b8f811efa59247989b26ac933f1487392869fcf16542cb9097150226d43fc82a3071e5e849ea84632cce0c544f28fe70c9a2414b2495e713c624dcb124fe79fce245c7c0907d1f8a516c20e813d077d516e48b9a61085e0f0413887ad2a513f9e1c782a327aa27943268f3d1e72425cb2495e713c63dac7f389e50c9a2464a344fe79fce18bc7e2878f12a223f2af3c41d276e104a7a2c6532259668644e90c4b54754cc40f9aa2aa9f3f54c35536f83a26702d28d1f11f91698e4a79a63083669427a3c89d2d456946d288f470b36698c267879126de1fe4aa7838f334226d414b9b6b353a2124a0c8f5d117e24bc49c893334d23edcc2887d513c23d149408fc52bce422c886951eb4d321644f291d533016dae44e887135f169462cd9a63099e1e449b787f9136a6944d7c889d10923d748c84f479e8e4e6caa75af986c60a5c1a7554f8ff2698c4f1841d071e133ccd0954f35f22274db59a69092e3d6ca2d94c92f056be69b78791136a21247ae91910f2226d44248f5d34c6278caa7894f26de668445f9a69092e6be44f1841d071e133ca9b9783284e443477d963f13c20dd4dba945ab5f31f547a28fc5221a65f2db5c16d2dba6daaa2dc9e3047204f420e838f291a516cd7c908936d5515e79587ad28ad553ed31936f2a9e4a1424b813d2a6553c63269402a6df698c2678fcf33424dbca78859b225e422c940859113c14f569ea8f00a25f53c47e79a6333424dbc36f8f2d1e521e4426789b5100e223c4399515225e4ddc4a79403b686500a9bbd36f071e4f54780512f8dbe1924464838f099e505c94389e31f021074ba6912ea9e326d446486df29e2698c7988f2d071e27944af99170ca604fc813946907d6236c20d83beb30327944af967d203e3f227b2c7f91f924214c6f8f65109969a6457894f1e8e24bcb088f2934d13d1e7a39610b4d324dc4f19a6934c6247c21784cf0b365844cc08fcb372605b49bb5a638b3622fcd3189e5366e6c941b1829b260622747a387ad21ce6b8c2178791136a125cdcc88bf13ca6b8c4a78791247e24e43fc898d353a50644c7885723aa5be4d6d93dcb733278cc8196371eba04f4dc79b26a5d3234ca345a63929e1e442c889e1117e66844da859b298e698c90d892312560a6c7a387ad06c610bc24b930321ce4ba444e87f9131a21247ae9b271f9e3d6cdcc8fcf13c211d42338eeb373609941358fc320f20134dcb5b9ba34a4c9cad4813f34a56e668eb908b08fa01340198eeb1dee41e4dcbc2472a9b406444e954cb72b0e64a8f54f1894a6d6aa6cc13f250e3fbc12394d8a46348c4a785509a0f20324a84573f84de5cfadc7c65312a244ac47e8389371d54b6a96917aa6070d4c239834ea5d311c423c834cb7270a5c84559a1b3420c54dc9859b25d2)))) (q (q (ReplayFast.packedGroup 6 0x5df64f288c5071e5df2dedd995280e278adecd2ff30b656649155a37888a01541ba9a36adab5b54b84518393c214848c19504b7af278c20e8ea4b7ab0a5cccd5bd393c605ac211939cb7a3108cc6e5bcfb33a5d6cbda58c58b221cb4c625bcd9f8e4194dd15b85a0a66e145fb5ba386c66e8ade5cfc3276204d49095bc98dbe1b84d935bc7b2e6616ab76c2172dd9699610c9a64a64330249904f9db2e23e74badd75b1a4d55064f083752a815906b84911b2c81692e7e1924934956f1620d9bc29d570b8c7555bc385c609ac1615bc193ca1d3cbfa5bbfa01e4eaaddecf2d1e5e1b84d0c553bb0ea54eadddc42d2abd5b5e10c91892dad6ee681e871eb76f0e1cba35bb5883a04f4ba383b7118a1294afb59f78e66278c20e99f6acaf4644491558f918a0e24c945053a0a661fcac7965736ed4b5e44e92d714b20d3add9c34906824242dd8d167240969bed3789e4b75f278c21692c6a6bb4d746b85bada9760a641469bad21125eb4c9e89e0a6d31b1c9b45bad852e52ec4a78fcd0536450c4915bab911e500add4c9c3095623eadd3c4cf1ff55b46d3196d0b74b129c25494a8af133f249d09788b74700e49d45ba1b1d244fcb665b9f93c22e0cdcf50dba1b657dadcfd4b520b96e76c3f92012091499ea0d9266b72f616c90092feac9b128cb2659538ace654adcdc9a5106968ce02a9168a3eb53ac39991f4b3a36744179917ab3a36744d194eebb16e537ab7cc89b2c6d6e6626799c92dc202fc1a55377b6ee616ad18c43d34613c067618fc6a05f0efc52483baa6871b6438d50afb0d64cec98390eb26124c146fb8de51bba0e24857503b98b244fca2dcc613361532688d9997352a401aabbc29b06c61ebcbce57219a1665c47ce94c51a4e6ab4b908d1330c655da824d04930fe563cb2b9972a643694c609958f370a2fdccb95b83a62a6e0ab5fd05b316e4c6ca6f96bea9b353644f252f3b4a64bca7cecd431f3965166a19944af6b350cbda572f9a82651280bd0172e5d5826b0493209e0b58246965607ac0e4c82d34d6071a593ff67fe8c50afc33ff462953119ffa4c4299bd33718a162de99b8c52a0b74cdc98854afa95e416a97fd4af25fd415ea578c4ea0a7414c82b530da0a64c32824d04920ad5a3e79c968eac4b0ac4b125091a122279ad89c28f362551ae1c3946a9fef1b5c36a8ff69cfb0a6473e52f5ac7e4bd2d1ace873469410e82198b6b22f3cc4c8b55b9919256e2d3ec8c134f947e60b891f8a28345044f2598d851a6632c4ac16d31294c8e99189e6a9cb0734a725abd893a6af2a7bc38929ed5fb679497ecaa1f543c4f352eb8ff64baac95c0bf3255530673f94c0a4fb24e443f927cb6770734d9d5ad781826b5ad62c8c535896b0e2cd9ac2af5b3ca4bd6597f8fee65fa9efc6cb27bd460e8c197e0a09f09aca86512f84e26c3acf5cd0b2509664614b84cf33215a3e7b5863b0d1154e62cb9538b7074c6cdc156bfb1165afadc1db832d7d668e62c913f263158beaab813d03314b7e3d992deb4a741249864fa1916a486a96fc51d25bd4a166419051250a4c447d09a5326363144622962f0e96668ab17cb85209258bcb4799eaa50b4cdc7fe94f3261a302c5fb9049170a1d3c2c887330e3d3a7662c913f369d3aae135921eb4a73164988913f26313e869888c532635543e45f950eb65b1d2ccd14ee79ffa31149888c51263564ee4a7914312456a763c89a9cb6eb129424b9ab4ac0722fcb0156c9895259a2d17d995345d496692c96c92519505eb0299b8a0fb27943a790a6ac3740f483d52318b36453a97cd2f92461680688d89c3332d54de39793feb2570c34c95503993c20dd481c51cb90ba3d9cccb50b5936a5474a3490b507d65d1ab08ca5f2e7e4922ae5c9e512be572aadcc6532a39442e4a4890d2f4d698e2ca8597212e253cd31829b052e248ad31c59b136a698c2cc85950b2e2a042c889e1221656e4b0891cb2a6e278c3fc8791212e68042cd89b534c616642ca8597150216444f0910b2b7258448e5953713c61fe43c89097113a6a74b0d9a630b32166c4da85950b2e2a0488585912b7258448e589e12a6e278c44e917f065a11f423684790f221fe4a0c906f212e57fc24b86d90e32439ccc0910d2b524692b0ddb5b1036586ad00d80d069611e4d0086df0e3225e48739b272322653488691a7371e6602d00c479301a425caff87f9092e1e444f09a01212e6d6c3fc84970f22278440f9a7d1f8a41f47e7941713ca4224dba8247009a4062d00c84d22366804798910d364e547cd8790891d2e684cabf5a0193c23f1483e8fcf13ca42240269a00b71f5b84d875a7d8f5a54a28bfc7f9092e253c3c890973032586c0e986df12f24644a019a5d22fe6c9ad2ed3f52ff23df4927561b8ff21e44d4e894f212e6d6c411881f2c36505c7e291912a5154de84b95ff0ff2125c3c8813d2a6e0e3c7fc829734ba509c8868fc521ce41f47e789e526525e14ba6889d2112541c7e1924f283269f4aac55378ff254dca4f813d2bfe125c4a787911f5a6c9c14d8fcf0dbe6e3cc0e9b5b13ca4ca4bc2889d06ee4224a839a9d069a6064411961b3276505cd77936b1dce6cb4ca4561b8f225064b0d8fa10fae5f4e7a497d2a397166c4da85990b2216542cb8a812b72253c84b830b23963d8449156118b2e5842adcc4cf364e) (q (ReplayFast.packedGroup 6 0x40ac95a927f069e4d347c4891f113a1d749688fbf28055eae2cd94eb35e65eaadf5d0851f7e214ab5bd14f04ca3d6c2cd8591069a278415c96b733e96fa63fb9a7cb393618cce45be7b0c663a2d9ec81524a963e6a0c98f8a8b73134a2d55279e96549add9cb850bea2e0a75acf97307d6a36d31871cb7cb6214bc85035a97a3f22b23c94f099e520cc5e88c10f5a248aacbcd1f2b2d4cc6a58871ca9933c147ce5a4b99066b7abb1d04930c6415cd5697632f7547b67a691ed13c54bde4a28933124d659e6858b8517ea278cc3c99671a6634d4b6092f705f21f94d725583929e560aaebc1d12bad4e2e137938b3495496699c99712aa93aa61cc9060aa4f3d242e851d3a106104a848c9e134266222756ce2d34c638aa74dc29b129e248ac56c9e1016e344c7828f9d1aea361caf4955324ce3794a77933f1b0652546b88df71ac262d4c3c95413159472eac2871ca60718ccc8b5be393c2026c07e9122b29f3a1cca750639d163a244f09079016e418acfdc9e3007667ecdf18e8713c63a2c981937b13ca25648e58e9b33f6278c98181791d5a0d2419a82c0a3973a94200842f124d67ee74d99fb23964244cfd930337c6474c7528e9b0b36278c74c8e871d164dec4f289592a4e3aa40e48e9f13c202fc0e89a9b24b227944ac86e10dbe25ec4bf897d125e248c9db8fd11f8a147c96094c1207a1d1449a8931299249b292cd57f207a49649365091b3f64c0cdf191d32122278c7528e871d164c0c9bd89e512b26f8c75481c91d3e3a6c5c289e12662147c960903d24da559462289e313ca2564b238d5b206a128cdf29a8cac8f6abc5fb9049181265ccc3189e50b36591c62c8c61190644fcb6698a11a2a53ccc5b974f31163c147ce8dcd20b64c6c98e9609379e44247448e872d9e278c75a8d6d245e1fe46ba80b7265a361c5b793352eee4c3c6c798792bd235846b88d8329de56246ff93b7117e26d4dba918aa1231fe48d951cb8b366a6adf2c3232d514cc637090e7377e3f440b69256a4b3256424b971d03ee48740b688bf124567ee9819be323a63a6c4f18e871d164dec75681c3038e279c5fb94f3170a4124c5b9aaf181265ccc31974f20b64c6c641988b263a166c4f289592a4e27848848e891d0e5b3c05b80bf16de67ecb048d0b1a263c14de79259241261e4ca281d113ce3a9474c8d6d1aea4cc4df289e71d4a3a6474291cb1bfe61f48048d5b2eee48bc6b08d8f2d724244dd99b3cb7cb4224a5d92bd058212a4df25023911e408adf2c4a72c2949666418c0913ca65749ac990b18b1474e74389e31d164dec4f28179085e6f5c4ac8926aa4f23147778ea507fe10bc4924eef918a103c4915be3a6063ab474d89e105366f8c756833527516f8edf19be11d4a0b0c7698eef24ad6f8e74d930313c60a6c3d987ad1d5a6f8c7e79191085a166c16083312a4e439c8e992592afd6f8e4f0829b13c6495c216826505856f8646283ff085e479292cd11b207a49628e5c9e3084605b47525303a6064a3274dce9b1d464a34981c42d13c53a8e74f8ea9223d3a6e74d8ea3223d5c0e4f18fc3276e5232defd2ff2e72342c8a990ad244d42ee25199daaa0b1d3ca82546781a6035491c5457a3126eda9b6c5970e66142c2e951f59e523cac8fa585f9ab648bc6b0985eb143316489f98a09ecb133cbec5a59892e6932ce2d13f338953e699c95559aea5554a4a59c998c26b7e89f96cc9d93278404d8ec8b4b70bac9d44eff9dfe0b22bbec78d368545fed759382a8d716847895a5da07a1d2410759df929e677ad51d5992a1969a66899a68aa2b125495d5a33a31a68ca89ec203040e49aacbbc9e730e265daa99c16b21856c4e1c79b12acb7596c7e24ec99d923b0293bc94d137a49daa19d45128655ffedbb985b2e72347c8a996c1244d6f763c69bdd2ffe54cc3d6894f0ff244f44da889b28061eb43c688c70ff24acc40f89b5221a253c20d838f099e3cac79784972a2a6a8cd2e83c103a604d448b921d28d623eaa99c78d37ba5ffc26789e12a66202c8868297071e231c7e88f2b1e5e698c8bf9bdd071e698c3c684cf1016443436c939f2ef945fe8bf89e1048e0e3c20d84cf34b66b7cce496e103b64a74a7c991eb5bf0a5c1c79b0ea2ff5df4d58817102d65b84dcc939f3322278c44e897b0e6645fad33dbab25ae500aa99c9e137ba3f44b869256afff1eb4bff52ed910a0d7441950b59a2a48228b4d50d30c551ae14e817328d56f76dee916913c23cac7978f31216a4bb424b82710f5654cc4f1839b13ca257c46393970eea699cd6f9981136a69643489468a16b6ac43fc953313c62794d31895f118e1e34399871f207a1d1425581d1136a42d44da89e329961ddc4c9961d1eca241431e89e31e563cbc798893726d942d620d910d0f5a6dec85a893912665324d0b5169b7ba27944af85210e9e45a4477945712fe519c4f28521238a59f4b415467aa66278aa2bc9e534c64882a99c497027a54cca2b5adfb5be519abbec297361d6f76dee977d13ca257c463878d34c642ec40589b52a3a1934def8f8d2e06500c44e849704e2202c7e882970eee54cc889813f026a278c92b873326064b8c7e491cb25c96f7e4059a7ca9e31074bc150bb8f1a231c7958f3121761eac4af89b52a3a223ca785bdd93c2226c4f289e10f5a6262bffc7f92ffd) (ReplayFast.packedGroup 6 0x361caf49553241e3744a778d831ae23584c3c8d271a266b7cbb98c611bba618c6f29aaf267e62d4d125547aa8e605cc7f96b7217e253c8c8987cb37b666ccde59abaf4266f2aa3cf5b2ad640f4b5b98ff115a1e444a789a50abe1cc48f288d511c65b8cdd490771fde07441085b2f86ba6c54d979378ad370d741469982b0bf0fac8175931b55e64c2c7fd8ff2eee617c3a589e12d36059caa388c5072e0e24bf292570dfe2a3499487913355551ec7f969b30be05a40b390892a8e5862918d9712e5e356cc3c996f1a4e0a3468f569bb0be605cb5b969b118a563cb2b569b93c6617c3a5874d0e865adc8c6969b062e48c2b4dc9e330be5adcb4d585fb1fe617c4628ed3072e29843c8959f02d26484c86938d35e24ffc7ad990d271a40f492b809d323e078cae2559fb0be0e24c7f8ed3118a5adc39889e317ea567c1858315211211dc23494bb1d323a5464191732eee363c6e68d6d245e356c34a8c0b26226eccd298c13373a5f8498d8d0b1dd64c7cc45960722324cacadd99731eb638b44a78c591bfe40f48be95a92d9e6c74b67981d1b1e342cb8b83632986347c1a793f306ee3184c318c1d183e5434abc81bb357a57d477b5b1d96de6c7463093f31a3e1f3c4915173b3722782acfc9e30f220e5cbbb855f2b3e1a546059bb317ea65cc1c48f5b1c5a1e444a783971da623149889a5318266e74bf0931b1a163bac98f8c592eee363c9178dcd1bfe35b481e9257243222741ba837706e2347c641988b03a2581cb7f96f5094e5e8c9fa9ba922363fbc7be92933002647ca6295f50432078ccce9173265652ecdb395bb32de2dbc9f98c6130c6413cbb1559f93c22a0c2ed85ed2df26bc4c93938d1d32567a9ffc9e10bda5be2d8ed863363a415ac2fd85f13c217b42f98a830e624ffcbd190c0b0bf63fc7ad985f02d26434b0c585f9eb61e442fa977731fe5adc6ff9bb30d2a302cd298c13373a40f48c689e330be0c5c18583150626320c86c98e71a3e1f4c1ba90c12f46684c2cd914eb0bf3d6c24b92bab1cf37746c78dcd1ada48bc6ad93112fc24c6c6859a531dd64c7cc45960722324cacadd8bf532e6278c7168c59227e0744c1990c1138612a4c739a531dd6622c62c8bf532e6278c24b8ecf205e617c0e88497016e553407f810301a2032c08081f12bea45ec1359b94b0bf2dbcc2f8c6130c6415c60e94452b3247ec7ec97251731639ea5d925731ce270caa68d8f245e37346858d6d06c64b5cdf180ff233e5064c3592532d964052c73cb6f30be6c7c630585f98b244fc6ad8d0b1ada6ebcb668d751a26617c6939966afcf1c74d0c85951182595a998cd1329916ebe68596ff1f3a6b7c68959bdb37a1722c7fd8ff0e962784dd7978526620c5484495c12a0e052cbf353318f2263fc4e097770e96278499888c5072e0e641c498e72fc94cc6c7f8f5b375e1d2c4f097852c33541cc9b55478e62551c46688cb34394fce6ee8d5b1b9a35b4b7f99711aea361cc2f95e930f2554c69393f31a2637b46f796cd07f22454b0c58ffb75e1cc48c698ff2662643414c94630b361c72998c79126620e5c46294fb207a5e14c249257271a027494e81e3323d4cc64f08a830bda5be4c139af0b1ff3d6cc7f9baf1eb65e14c868497257563fe4f085f30bda5e8c8605345892e4aeadd7d6b713c66ebc46293452906605cb2bc94f2cad567e1a6981906c6567a9a2dbaf118a5adc81e894f12461eb43e59345062e11dc23489e30e62686431994bd214a47b484298fea68b1cc49a2873113c66ebc46296b72eee3a6c998894f12461a543e587ad1eb64634bce837706e20d8481e9a19214a3fbccf781d121ae3c34b7a96692fd14d16cdc89e0afd35fa4bd15bafb75e0c5c4f193450e861d343a596b7231a48c2d8fd863363e415a918d817129e1e44a4189c123224bdc81989231272230480394eb246244cc426889d212148de49c9006b75f278c9a296b72d375ddcc0b874d0e861cc44a787912906464497b9033124624e4460900729d648c490c889d22666904d855345a68a0c2c24a8f5b25754d164f19345229d3d2628e983e9e9f6eb484553459ab6278ccda86951a165adc6ff8731231a166c2c885970b2a4d146c78d6d245e1a546059bb3190616444f085950b36278c2af87311e963d3c7a68f492d365a7c95a863323226ebc91b828d2e2e43a42e352379b9a2fd4cb98c5934a6304cdce986318c26b7c775988b1a2653246ba8d872bd2554c98897e126364c7cb039119265656ec68f8d2730f235846b88d8329de37447569236a68b40ac294934d268a1d74bd5831732760a6c3e387cb23223f3c319908925365ccc93f92b512363e2485292d11ef66faac9dc5950b2e64eabd5c59b0abe664cbd5829b0f5a60648b284970ff20c5c95d57ab8b2a165cc9d5baf913a0dd49f756b7899e5adc20796e11eb6125c95d56b7ad6e278c1c78731231a0a5cd87827137d26ebcbd5871cb75f3d6c1c784972575689e4f19777052e0e3cd87827137d23d6c132859b0b2252c4a759af3069a27847e7836105723f0c0ed92e7344e6ebab5bc38f08364634bbb829731ba480c1389be92d6e6c4cbd5914eb6270e3cd8982970836637490196b7062a0c5c1389be904ca253c8a78791052e1a54398859b0b22165c2ca94eb13c2570c7e794bd0c665b1c8f697330572))) (q (ReplayFast.packedGroup 6 0x1664d3a4f3fb0c640ead46da8d1e7e0a5c36989e7099e074c1c7970d326e5b848449b0f1f9609c4df496f29f7f3efcc205bb398c26b7a79fda8d0da655acd4686d10d9e46444a78923228614742898f3f1f9661f46e688c5206610bc3c88ddd1bfe1b1cdd986951816694c6099b9d19065afc775988b0da638b44f38c590e32074c81e918d1a16581c91797771b1e5c8c8c6903d351a1b4c36386cf0da246444a7987d206610bc49188c52286147434a9bb30e3231646419a531816304cdce8eeb31163774b5f8d0b2c0e5ddc6c7922f13c23cfc6e687911bfe38b44f387310fa60dd41469933211a278c5fa8b6f2a7a4b2c97b893926da65ccd8f888511023e2cbc98d5b18c24464d6f8d1329924cb4add955520ca0b1c13599a52f2249b2b91cd1f2dfe5c8c6ad911922e235b499595bb2a466eb4d7b94fb17ea65cc80c96cf315a6b7cdca8c6104d645a2a91da5318266e74b5f8eeb3116342cb0391191ada4cacadd96ff13c240f43988b6f2a7a4b2ca91888329f265c4b67809b2f26569450e9122a2e3347c81e894f30fa40cc21789232eee363c917855f13c237343c88ddd1bfe38b44f3873122e253ecc8699bd37ca3b349709885016e0414132993ea5c3694c6099b9d2d7e3bacc458d0b2c0e4464b7f8b6f2a7a220ca9196cf32e24cb4add94f8b7cb157c4f0873137ca174413280b71f86027497080cb224545c6d298c13373a5afc775988b1a16581c88c8d1f2dfe40f44a7987d206610bcbbb8d8f245e157c4f08dcd0f2237746ff8e2d13ce1cc44f18bf525ee24e4cb991711f16659c05b836325ae04143ee91231f5e5e42cb3cbf532e6278cd298c13373a5afc775988b1a16581c88c8ddd1c5a31645b79b1f18c26b7cdd78d13265a349cadd99671ac235dc6c395e924ce53bc6c18d6d1ae145c668f8d8f245e27842e8919d016e4b5cd7b8d6d0fba4cacadd901923860b1cdd18f76b27f64fc89154f99ada53e46f79171224e239c7e08f672c6d548ed298c13373a5afc775988b1a16581c88c9523325e56eaa91cd0b34a6304cdce8eeb31165bfc74690192a465552766c9e101365e4cad2833d2245548e82e96c132e1406662c8fd72e425552b91c9e113ce1cc424a972306ba4024b9892c5098a132c4e184a720321cc4d7b953d2596207440a95232f254066a95833b06924064c5894bb1d9a3c24ca1910525956bde4f080b737c55e4688d909d2c6e3efc4f955559d1261ac99c8d6d2aa964cea7d842d051a1cc44f09785321a53641cb826523ce64ccbc896a735ee0b347e3814534dd53664f0925720723f0a9b6c42f351a1b4c4f3828d0abe24cc49c8719207a1cc48c6835d201209bc24a9179234a3fb4bc88f890eaa176c2f985ed200e4db440a90a09e1720e4999888121e55e464f08375350a5e4c05b9790b2db64acd0a4e859d0a3a0ca5d996cac8f61e4ca25547ad9e61e2c77c9e7092a63ba93cc59b0e396a363989a8d13ce265c93c94e70e393a6ed608e9b2c695ade14b8e9a9fcf0dd47f35a8db51a5adc4a79547217e61f43d698bcaa8f551cd46964713c65adc34a903d0e62463478589e31fde605c4a789c10e96278434a918d2b26165c8a18923204a46441ed83d5145a53648e54f0bb4de605c3c8894f1382564c2cb914312461eb48c8965b2f62563c09f83cb23973fd48175a71827e5b12aebd8bd1172575ad46da8d2d6e40f47cb89a50abe253c456873130fa62f43e5863920ee0744c8f9b4b2fcf446cbd159b591aa24b2d46d5472d6e6ecc34a8c0b34a6304cdce8731351a66d4bf39a7111863a6ad38c55f2a8e53ec21687912d6e1a5481e8731231a5f9c8a794ab31b2230cac190a513c247943e58fef34e25e1433e91cb1e16221419783630b8e4064d098f8b0c464274b1b8fbf27f53c2e4f08a5934d60dc416082bf1e1609947e1938d20fe02742539123367a647acdac6953766302cd298c13373a5adcaa39a8d336a363c6e68d6d215e48bc98897e12636342c775931f1906622cb038d5b22324cacadd8f5b1c5a510c4a78c591bfe2fdccb9986318c2692c68994c91aea361caf49553241e3744a778d831ae23584a9c85970b2a450c49187bd0f9e565aa9cc7310e39565e69a9596b67b3ba4db651cb830e472a857c6953766302cd298c13373a5adcaa39a8d29f64634857834906766eb4a5d98b11506176c2f985ed367942be34a9bb31816694c6099b9d2d6e551cd4699b51b1e37346b6922f26225f8498d8d0b1dd64c7c641988b2c0e463481e90af06ba1cc4bf395391186061c74d9378a15f2fdccb98c592886618c6309a4b1a263c14de7932b2b763d6c716835d092a09bc52c842d129e37fc3989b151e463a9c5b7871d0b2e1654d35914305aa248c68f87bd1a4e34d4c3c972f1aea361caf49553241e42bc6e8959929de4d649ae8d82b67b6cf492a881d214154e61ae87312fce18cc461928723ca3a6c7f791792397060c86b5a8d8f22373460593112fc24c6c6859bb334a63bac98f8c591bfe35b439889e317ea65ccd46894f2396644ad46cd8f14b26a3438e98d919065f9ca9c8e2d0b2a622c31988c32b0652f4b0391ed2bfe3a6c3de87cf0f9645348158d351a3e14ac9a696ff26921d74cce932b2b764214d1289e304de0d74aee92b51f124b447df884b10a63da4816881723c568966ad99711aea) (q (ReplayFast.packedGroup 6 0x650ccc88dff1eb655ac24b81d1211a1e444a782471a3e342c05b8d8f2a2a4b14dc58d5b1386320c9a297e92e6a052c09a902f2b6a62dca6f988b1bba38b482d931b245e3734c35981f1f1e4fb47eb929311f66d54816911b210a4512b9ac9e1211a1e441238363016e6eb47a79105009a530c3eb941935ee3fa2adace8d1d1e5b52bf4c9e101fe699e023954cabaf27847ad956b211a1e444a789e306c602dc4e094833476575c4628399072e6eb47be9a672de1575e4f08f5b211a1e4405b89e3290668ec24b81d1129e4b140fc8207092e07441b189e1016e4d143ea889d220a44dcdd680cb01a204d40f85991816e5c34cc8582f929e248cc1787d4ad63428488d820aa4ef22643a89276b4cf1ff4d334e8585323a12be6c1d1092e5f32ca5c0b72f0a3d3aa77c20303f64b12d6ad28729d561fea7d95231f85650eca18f9730fe1eccb79836335aa253ca7789e1016e0a6c882994b048e1cc438e94eb0c725ac47f787310abe2694aeb9077147e5fa2c3fd943129e61f2979d2f330fd4bbe4a8892aa82f1cbccdc4eb5a9f6548c9e3591db23a5c52d1dc29b0f220d8c8c891052d45652e363994ab7b74464996537d807e4df2ca1d943099e6b52ca1d943071e6b52ca1d94313c20d8c14b8fb711366f6c0b5803d084668ec16098412f5a253c7cb87911d6a1f5cb7994bd23e6505c9665bdb9f6e650c4f09bdb0d9e5eb475a5bdb93c61cbcca199b913c1650ed6a9943016e0d8c14b9a3b37b661043c8894f220a1f541c792ef0f5e56d2882c88f25ad650ed6a9281052e0d8c4f19995016e3e443c899432112253c7e791050da25cd496b91910fa9441694090891f9e278c7cb9a18b287278cce99bd4b4773f6cd6a5bdbb7b63edc1d29a3aa10305448405bdf9a3e342cdef592f81325c22aa3d5471ac14bbe0ec92eeb7bf5ffca229bde9f831d349695b738a2e1824db959d9885a04f4b62508fa11e6762cccd99913cd53be7cb9a790f6661f2933cb8526925ffaca5c7310abe3e5c38e957f329653aaa8ac9e70616545292cd8752781607e6e6931f2c0e5bfc88c981f24b168c60239a309f5f22fccfe52599b9a5b3cc3592589e2f61e478b9512b3474c44cd15bb38ff262a2c23d4c5308d625ec4b935eaf2364fcc3c59e9a61a304ccf4905d2f226ecacb3c64d345564feb609358b3f367e4832567ba88a5a7cb3d52e1876a0eb49624ecda9524ea2badd72f2eb66512df2cb9b0c3e2e6280dc8ad24356026c04901aa9f32564c3e5169927240cac56c2932a4565de24b91e324093c5e5c28f169d0b3a14cbb50199a3e6f7aa91c03d085a09948f055f5a9ce57d28b8c60f01f53c5eb6092fcabeb233480791912ac13ba668a8d272a25478e24b96aeb3cf1ca4cf35125a9f66eb29a4cc6f043a31b2981ce911d1e5b3a816cf331e6a5f229a5cf3b1e7a5f22744ce871d125b3a815cd0b26616b564f386d335a967a6cf49052acf759eca864f71a2b23f12932c5630aa64992a76d5e91c5a53b2756c36321125bc2adac363375a56d2d13c0dd069d6c7e3de87c330f946664a18931233148de01e836b04de6c54526975c9fb710f41cd9bd0b71f4d8c8ebd8c926bd5ea64a797a8b7a305acde84f4d87125b847a6534583a2610425593230da66a3439887229e9b10f420d98dcade36eb4b785409851a50227a5d785211152de84494f69f2361042558f5b07124302de3c9e317ea5114de3527b93ce26d493d5999b21a5bd2c74d8e935bd3d9e7b385c6b1e34d6c6b05b9d98266e727bdcf7b31e16696bc29186b08361047ad89e6b0831cc4c2086d1351a165439058418e626a34c20936d099e253c8c8871f0b2e450c49158b1af0a62c2ce4cc5933916106c2099a5129e157cd468731293227043c889e1333223043d687f737d23e44bf28f7d289a52dc1388fc91e963d349a2859b23ae500c44e889924326e3c4968fb5325a1c1437d89e3109a3f6c91b5345b51a6222cccd9a50f2227044a79a8d2f623ca4ccc51d7851a42341ba980d2fa56696cd285972286475c9a28f3137d209c4b2b9b8f852e0e3cdc75345b34a165cd4696f32afd4296850919f23a1475ecd28791129e165c8a1859113c2698c2cd855f30821cc490c889d06ea475c8528f31268a0e3cb2b50a5b34a463485289e3363e37fc0b59a26b63f66942c88b85214a2fdc82489e129d6165cb79859b308248641ba8d1f06ee0dc444e8c83363e698c7568d5b1b1e1cc40e88fcf0f22450c8c696f535e24fd48958fef1ee240ac9a5902ca3af6d0c14d91d730325f4a852d9a50b2e5bcca758c8322861644d318ead0b366c7cc20918d214a4c0c7f78c0b205614ac9a491251bfe0e3c24b92baa24b2e14d298c13373a18cc7e789e124320dd468f837706e222746ad8d8f0e6207448164f69af0a2fd2816d22f170a694c4f082471ada342c6ee96f5094e5e8c88d902d1ed2084c8928fd523c63ba410b96cf134a664c0f195f51b9a464c9f694bb1bda4774db18f169efb1e444a788fb1efa4092bc8d0572402618a977c13325dd6696d469a74aaab0a341749ba2ae47501cc8653ed9dd65afcc4593ecb63f1cc4d8f86d10b2a6a3439058b1a9f662c47e15b1fb51a6c7cb91859113c2165c8a19841351a1cc4d58936d2cad6c7e4f386d32afd4db63678722b2675b04c3c57238e626a3438f5841b51a) (ReplayFast.packedGroup 6 0x539c90b892b2ade19448675abbab726aead40d22f222d556e3269468a55f4abc20e91ff2c9e6a6409e84a332564edc7e19ad72ab645ec04d808b350208d496190c8a2d3188c8a3581fa67a6592dc2d30d3709537ebf094de9d473784c05d5533015551eaa38d70a6774c1c99d5495a61243aaa2ac9c328a93ab6af48fe1265a445cadd8dd1267a37846fc8eacb17f37fcc5f533fb31e490e7f08df7260a4cb488b95bb1ba2506c6f09242aa3f190449b9788b3b724dc8ef57279bee3584b939974b36f6b94db45201a402414acf3cdff26093ef63d78fbcb3f3088ccfc59ed9bee4832cbad20d32e96a8ec2d9aa3372d65d6df19974aefb0bec94753f99eaa4fe2ae4c8790e7a5722aebcddd1fc16eae3fa9baaab6f56dcbad5633ab6e6f3aabac51d350d5b2eb6596552ae944166e69104b0876d0c8425a5b86265b1a9dec74d277942a6bbb90a8b76310b4dd85943a07a1c8aaa0c9e1016e5502771cd611e9148b688d922c9e934cbcadd8d71332257a47f0933d255243acce89a8b1e91435e12381b3008e253c77790d6a24b23141c494b89d6b4c1c75a533ba67643aa882d10528a24c14ce8912521d5652e319927ea4034804db45493aaa64d8ca494eada5523ab2cbad9d120b16d966b8902d2ee94bce824920125e555d699c99712ae9400e99c95e9200553b6995940d2b7653b2c5fd2a91bee3ab67569058a92761fcc2a540fa0e6503a756d30533a155d6954940d21d655d4ce85125a2525c8e99e955321de37727a4d117260a3744a28587f9ba24412a91cd0b2c0d3ad68758df726774c149845365a6ca37d2a0dd41b2675418ea0d8de6aaa7554c99d5105aaa6379acc8cd771b114cbe6ba932ea63335d46c4505ba0b64c6298ad31526314c6e82d931aa6234c4498d53079c564c1a985ce2b26154c267159308a55338b49835be39c5a4c2ace8ce2d261148b644e903d24596d76dae89e4b01360244f05183a3062792afdd6652bf55866b0c89e6acb7450cb2d5bb59f566ed2811c5992045436e86d89e6ad1f3cf4b475505aa0a2782dc4db8933a168de1469a36b6430e1cd905a359cf668d2c8bcf2d322d55862cb95609ecb3d944f351f983aa47e2a57d057295d4abe21092aeb12b0754c4a54e5871a5392bf6c7b32fd9415e8299056a15342a47ad89e6abf757ecdf1889d255142a68549991099e441452c8363051a418ca03803d1d6a548cc3f93a9271a502c7a49064a0c70a341b184cf20c6278a7a4c139092e08e4042821703e1418ea0b86cf26e2253c3c8906311823d22854d0a913c65c8c8924f4f91365e8ab91d723280e53ec1b18f4f1d5a524c05d839723ce0b2cc5f5125a152278ca7d999126e2226c3c88363224a00f4a918eb527526d94cba87fd329562fea7d9125317e0994db250a9a1520d8c1468ee30626650c7e79089278e530c16a834eb287650ccc890a9332a0d8c1468ee326e2253c3c88f4911826fa4d708271085e0afc0199b9521113d269b8919111365ee47a4803f34b61f7a771d0a906c63d6c9f380bb017a570424b92baa1536644854838f220942a6cc883630f22226c9b890a90ffa0c54ca98ee3308600f4c3f938f2c664ea2c21d99121521ff444d879132a63b8c1b1984326e2575c20d977d1f9e4224a6196332731575e8829990aefb4dc4bd69143129e226c3979803307e4644df4977d234e4fbc1388fc923c2487c31d8f7d007e1fa44d692b50d6e683a771d94333224dc4bd69143129e0a6c14b9bad12523f3c217983f37d209c4dca50a99eb60744c9b4f9fb6863e7c7e45105a6e25eb48a1910520c7505c3679656a20b0d8c4f19125085a00f415f82712f5a6fa4d3c594bb2a658cac21cf5b2ad558ce4a7918d2c661f5cc2191910fde40d27a0c59f0f663d02db9c74b0b226dcacc8d94313c202dc1b18247332253ec01e842d2f0a64b4ca59bad1dee61fc88281db013a502c8318fc7028a04e43c890a90d8e2704b1b87032afd42a685482091dc61164232902eb3232784123908d06c6278c397894f0f220744cc895d714b264f4cf699e7118a0e6423295c1375a248ccdb917d2b523f2ca6187ad2de6470c3919a8d0fad679e68589e1211a347caeb8c83170a694c5fa9049316e650c4f1999133da537cc4596ff33d6581c6b68a59327a132c2628dff1eb655ac6ee849703a238b482d931b048e0d8c05b922f1b1e373496284a733ce650c24b81d11eb64b144e1993d2ad61e444a7872f048e0d8c05b826f011a676c42f951f2f46467c88d87fb252668ec80498410fae425415f921f1fda3dec8f959e79ab6446499595bb33ce2274882951f2bf60abc1568d3332e235d46c395e92aa6379499f94951bee4774c359503008e3a8c94759e79ada07444f082471a3e48bc6c797a333ce446c42f90632526508cc0f59e79ada07443c8894f13c2091c68f80b7245e363cbd1919f22361fec8319293303e6f8c10c918d323e679c3ea5a3babfe679cd64551f86c64414cdb829b3592547acf3c7b3228567b652c993d1eb655ac24b81d10f22253c05b86c733da2704a4199e70e061d343809a3b2fca45a4d6492f7118a4454bd18889336e27cc09a973cabaf27840e8908d0f22253c1238363016e575c9a28399072e6eb47a796f1220a0134a61846935ee45f48e18f910fad4d165c29a5317ea4124aeb89e11ada)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x470cd3f8fb5058555964f288b512b21b8436f9191125e24d44989217132655943fc9bab2f4e4754d58981aa15f55fc0e986e10dbe485c857919113c66e44bfc96610ff23e5c87394eb0a3e3facb0f97510e3e47142df91f334fe5feadc8c9e52afe1b8445a86df242e25648c8892f116a264c4ac87f92eee5e9cd95956535622344dc855b98ff240f481391d523a2665aa8bd685363722fcd8d951713ca4eac3d687b321ce55fad8dd517379222fc4f2874f170a40f4d8d90ef2a2e37fc6e68b6f261a311499b9b85285a4c6c626903b263a548c62c8c61227e256468f8c09366e6c646c78d0b2dfe56e4abd81d133b212acca48389329e59846ad826b32ee5b3c88c99712a1a442482e93452e0a344c69398791ac2320cc50915326c26644af48d6d245e5fa4997935f292556e64f195b934c6453aadcc9b5237955ee3fc91b2b637545c7d687ad0f66439cabf8c4516de6e14626930d266e50b481d8d1f2a2e279468596ff1f5a1ecc3d690e7117e3ef46c78ddd1bfe373498d931d2a463164630913f0e9e1d445c29b1b027a55ec3fc81d1092e698cbac96711d8a5b3ccce8c83229e5b34c518bf72b6e626c6b18d6d2b7248bc6b88ded281a4cfaabdc9e52a2e3eb43d987ad21ce22fcabd5b1b93ca1d143a895171f5a1ecc3d690e7117e25644f187f9204e5e9c4da879136b61934862898f11126c6aa8bc8bf188a2dbcdc28c4d18b2318489f8c832d9a4c3499b942d20762794a8b89e3243a55fc37086df2716356c815919118122fdcdbb8d1f33164c6c98e95232c6637346b6922f2eee4cbca068d8f1a163b7cadd95e91ac235c488b8dd120c6514489490ef2c9e688491789e526ce4d8c97d935f170a626ad10d80b099e6f74d1094b6a2535ddc6c7922f1ada2794a8b89e3243a55fc37086df2716356c6228b6f370a313462c8c61227e320cb668c0917ee6ddc76f8d611ae2445c9869337285a40ec815940d2bd237346e8906328a2347ccc5931b263a548cb19932f2b76342c3fc9191083625646ee902725f6378499e864d170a4214c4d935f26c64d94906912921d64c241c789791f6a5e0a8f1d64f070e133c0e88fab2f0612aca7b91e3296e3becca796dd35ae3f1a7dac27126654e2ec95938aa43b22fcbbb89e52a2e278c3fc8751207a106c90e8fb5099e6ac4dee838f12f225ecbc190e704e23f2c99990851efa593ca5b4fb593ca2564a8b89e3207a1d4468f8c4516de6e146268c5918c244fc64196cd17ee3024dbb874f170a3e44774922f0ff25ddc6c78dcd261a4cdca16903b33164c6c98e95232c6656dc99695bb1ada5034af4921d0dbe1b848c8892f0e8a3ed487792af1ab635846b891171ba2418ca28980b26ce4d8c9af8d0b31353ed63fc90272f4e57dc3c889b50c9a43147da898f132258a290ec41b2f8a46cc26781d137ba0e3c7d595b9095653dcb27921d329e5b74d6b9976a2170f8c9f5823534f556e64ac95b92f4e442cc1a8791136a6874862891311126df2a9cd8b5222e54e2bddc41b070e5b5c83855399bee3744751cdcd1bba62d4751551788360a5c68f8c4516de6e14626930d266e50b481d8c5918c244fc64196cd33164c6c98e95232c6637344f289590e66452cdde8b852a2e54e4abf871f309e5ba40e986df0b2e363ca759191299e3f44dee9627245e1e2c8868d6d265656ecbdd8bf5314619dcadb92c1256e50348c68fef2bd26bccd66992b1ab635846b891171ba2418ca28954f070e5f5c86d57bb9b9a347c6229b85189a4c3499b942d20763164630913f2d9a662c98d931d2a4658cc9178d6d265656ec3c5910d1a16344c6938b8513ca493420d8c092ffe3c5c6b195b732c235c4af491171ba2418ca28954f21de6edc1f383e930165eec9b393011f765312aa7c78b13ca2564bd3954f136a3eeccd0554f9b9a37743c691a71bc24434cc0980b1d42553aa9cc9e512b26ef4a8b87510e8a483c36f87192322585ccfe962721ce24e4dee91d50ff257dcd4e898f2c51483e399871d34c61fe48d955179242539ca8b5a4b93ca25648a050af916a464449b9626a533085c94c4eb59ba23ad2c2fc4970712617add5c9b50f221ebc45f8f7d37556cf620d959922123ddca2b56879bba37346b6922f265e5a1a933cd1f22a6499c85597c8a39737b4b2a83a935070864d415543ad062e12742c9e71d0a65badb8c9e513c21d3c2c889e729b66dc43c893a103a2133ccc2954327ad45161ee9894a7db16443a79b70b7b32dbcdec985ab13730245b79b77227e3164622989b13c95cd66fb980ab1373e44c4d58a39a3e342cdc28c4d18c25b346898d2718122794c3c98a32d824172db8c5670c0e6dc2bf4d22f222d3b7e68f8d0b1a26349c89f8c59188a3ba4c518edf31413e4689f8c59188a2dbcc50973937b3507c97f9bd91e7647ea9a2d85b291e4bfab9ed0f1204144b64f1895927366ef43d987ad2322439c89686352afe1a2c805589b9812626cd5697feb137347c60489e522a6626cbff52f79eb2174275ad06328363ad2c74dadf31d2523ca5750c9926e24aa961d16f2aa5433e8fd92fea717128c1ae9a99271550ce28f9560ad57107409e84a32c0a5aaa957d4e9255d5a1e9af95bb222e4d8c99e8dd12d0e50caab7d36326c963f614b98fcaaf76aec3d9957aa92756eca4953cd93ca25643a493cd0b2a) (ReplayFast.packedGroup 6 0x5082db8dba92589629ebbb98a69dbf31145b79b85189a3164630913f2d9a30244f29b771dbd629ec5397ff3636279cdb8989b13ca49dcbff8f97314e1e444af9b1b34864ed2db8dab136e14ed6456873313ce074489a838f13866ea4d85912b11ae2364a75933310ba4ed2c4dcfff1b1e629cd8d89e73562356c6418ddd2ffe45bc9178d6d188a2dbcdc28c4d261a4cdca16903b18b2318489f96cd2056503498d931d2a46446499595e91fe24ce46048bf736ee278cc53879113ca257cd8d89e703a249dc45697991a163b7ca1098a51bee65d46f98de11ba64d8c89a838f26be270cdd49b0b31362404dbe8b84b14f35b44f2895f16de4c346229337370a50b498d8c4d20764c74a918c5918c26c6c4f3913f245e5ffc68f8c091bfe629c4568d0b1b1e5e647848fff2822493449b91d92cfa0a6c842996f1ab644649959ae7170a64d46228b6f370a31349869337285a40ec68f8d0b2dfe3164630913f356e48bc5b7930d188a4cdcdc2942d2636313481d931d2a4644649959b1b227e3164b5c8d611906628ac9acbf5326950467ff97ff13ca257cc539b1b28223b6c6ad541198122dbc5fb9b772ffe27944af98a736363114dc28c4d261a4cdca16903b1a3e342cb7f88ad2f32363c6ff931b263a548c917911919065042d73c89b20fa5784d735ab7a05665c4b8296c130093ffe4f085911ffd3c266228b6f370a31349869337285a40ec68f97ff1a165bfc4f2895f115a5e64c538d8f1bfe35b498d931d2a4631646309b1b13ce44fc9178c090e9e27845c28c832d9a58cc9958f0923b20a6ccb78d5b20565044b5c9b771ac2628c5fa4f09988a2dbcdc28c4d18b2318489f96cd261a4cdca16903b1a3e342cb7f9b1b13c62fdcc4d98a31ac656dcb5c51cfa6064d2cb594fff93ca27843a789e113ca257c7ff91cea82331146268c5918c244fc68f96cd1dbe5c846b0932d2d715b6e4f08b83296a6012bffdb1b13ce5ffcb6d9817071e125c8f889e512b2106c32b89c10f2265048a196c307d66edc8178271027e6fa47fb9410adb75ffcd8d89e7092e5ddcb6d8dcd1b1e35b45b78f651ab6279478489e3249a2fd41c781d1258a270c2679b0b12b2320c6858ddd245e4c346229337370a50b498d8c4d20764c74a919119265656ec62c8c61227e3024dbb985b2e0a40aca0695e91fc24cf43c889e51dbe62846b08d71222e3744a288de132ea37cc9b28ded26c665ec933935e9e136c6c4f384972eee5b6c3c889e5071e074496289c32256133c95d8315062612a4d8592e71eca0a5c4ac8fab027a579ca7896dd32f63c24d5b82711df61134d3e903729d65f548ce8fef03ea687c812984503d2581449090292b625f728ced49f027a0a5c26781d1092e6254d66925735ae60748bd936b13e15ffed8d97ff302e55ac8f850f9b11640ac9a496cca3e32794b10994122855ffebbb8d8f1bfe35b468f8c4516de6e14626930d266e50b481d8c5918c244fcd8d8c832d9a662c98d931d2a4658ccab58ddd245e373460489e51a16344c69397ff1b9a347c6228b6f370a31349869337285a40ec62c8c61227e6c6c64196cd33164c6c98e95232c664cacadd8c0913ca472c76f9b7717ee437c8f857ff93c62fd492690df170a3c5cbff95b71ac63d228f8cb853145472e216813d2ad637744f381d1092e3734adb940d2bd244147f08dd1267a445c9548d7121d63584ce88d5b260a6a941378df7118a472c1db8def1d3647c2c9adb7730b65c14689902b1a4e3c5cc9a51cf93ca1484bd6889b20fa473c83990f89db7279ccb7830b32560a64c775859b2826162debc5571ea163a65c29ba131d22e6c5cc95990c3248aa92fc41b24be00d4b999bd7052e462c8d48edb1d8a07b40f38fc70ac23f6413591ab076e4674be15b1191324352a10cd611ae248bc88b565d93c62fd49269376b48b166443d9a44b2132274a0c5b7d8f22257c2908591113642ac3eb8f9b23b63ee48d58fc936fa6422857cee91ac16c6ed8d953513c96c6e45f9b1b2fda42bcb2e8f9721cd5976b4290afb636279479b8f352fee6c6cbf689e50a3225643fc90af0dc21b7c87391912e261e2cb2e94211eb2443491d9b190e2e1c64d8850afaafe1fe4be289e536363f4c4ac903d215e6aecb02873313c604f48d991e303a23eac86997a6a15f5ddc6c78dcd245e35b468f8c4516de6e14626930d266e50b481d913f18b23184d8d9be513ca1d3c5c298052e0a662c98d931d2a4658cc99595bb0ff25f14a18902d1e663cd46048dff1a16344c69398792b6e5034af490af2c0a1ccc4f18bf7190604f480c93011ac635c488b8dd12b12418c0e898551d8a5954a0d50af9a3e31145b79b85189a4c3499b942d207644fc62c8c6136366f944f2874f170a6014b82998b205a342c6898d2730f256dc6ff931b263a548cb198c0920ba50c48575abba07a27943fc9b1b2fda1c74d5d91e3241e278ad5dda633575478e21691e3236542bebbb8d8f245e35b4a0695e91b9a4cacadd8c4519061c74c5091531ac635c488b9a632b1156c6ad8990927c56c6e4f29535363627844f289590e9e16447ff89e113ca1d3cabf5b1b93ca2564d8d8993116a48ec85789e5363622d491d899312b240f4a8b81d30dc21b7c38c9217232244b4211892f126224d4ab297f92cc2653c3fc8f9723aa439c28f961f2ea2)) (q (ReplayFast.packedGroup 6 0x3584c3c9099241262847c8941f2a8550563fc83870876107409e88bf136a46ccd839b7503a65f5ca1396af282a3bec1e883d32a4a45ec10c804920ca0b82a52c2710ff221ecc758efb03a2698c24b9835294a514cabf872d0ea25cdab95c9e52a6a27944f18e852e565ffc0e88fab071e53c477d827134c60a8c45f8951306a26d4aa887f913c63f54c758885353e62aaaa8d551207a592438f957f290a58147e498152e3955464f289511f3952964da87f912f25214a529551302a43eab9bc9b50ff26d6cbac89912e3a5cdca964f9d917e4374bd38fef07f6556474396d4ae572794a9a97771b9a363c6ad8c4516de6e14626930d266e50b481d931b263a27944f18c5918c2320cd6f9609223248bc6b6932b2b765ffc74282a3117e26d48de81d30ff26dd44a8813d1a16462c6899331281a57a4b958b850b221d3c38f943b2c0a079c92f816d276e3accbbc53a7931e4e9ab95cddd1b9a3f8499e913f18b230245b78bf736ee278c62289e51f224824a898d611ae2445c6e88de128a24c2cc0590591bda37bc984891507f2245c90696b323f65cac9b25b23ae6240bc2179b229d0b3a147ce9103302e47c27cece851f3a31145b79b85189a4c3499b942d20764c6c98e913f18b2318495096db2e0a58246858d131e0a6f3c4f089e51bfe5ffc3a7859129b6279c0e88d6d13ca440c4a88ddd227e48bca8a9985118a50ecb5c88930fea50fab5cc9e7246637346c798e524e6320c893973929da4824c3c975a9f3b31145b79b85189a4c3499b942d20764c6c98e913f18b2318495096db2e0a58246858d131e0a6f3c74291031bfe27946ad8f9d1b9a48bc4f08d6d0e9e1644a6d96b92eee363ab5ccddd29da4fb489352a1aeee48bc4f28e8522064a845b7930d188a4cdcdc2942d189a40ecbff923312a2316489f8dff1b9a363c76d8d5b1ada2dbc9869337370a50b498d931d1a16581c88c932b1bba313463089e519065b34689933129da5ae46f68def1ac2245c48a987923f64824b9c9805170a1d3c9f697f4a207440c4f352a193ca31145b79b85189a5ffc6ff8e85261a4cdca16903b1a164c6c98e960713c630245fb9b77245e5ddc9198c451b1e3b6c6ad9119190635b49958ddd18b231846e69adf2662344ca7696b91bda37bc6b083f9122a61e4b5994a9b14248228dbda09205e53841f293eb2b0e46dca5492a0ac07043c4f84e859d0a54d44f257199d2a6f2a742cc4516de6e146268c59227e31847428c832d995976604965d13c95b6e5b796dab7b330244f28b6f13c62fdcdbb9bd8a1fb5ccc87e581f9b9a4cbc9af95bb34ae607c91793629d0b27947429719117e2544b0189230f6e492e87399b2ae335c6492597ff13ca3a148a589e106ea49e68a589e1377a1ccc255838903a22564de4914f2afe49e42cb94e7207a3b24ddf9b1923ca65dc3e487cd126624e402491d53426431a925c9e512a222fcbff97191d0a6c94495923f127222fc9259a630e6626d43fc828d22966ef48a7871f13c225e48ea996f290a4ccc1388f8d372a439c8188fcb0a161dfc8449839268e66ac1cb94050aba5c4275ad32d222e56ec75a574184de0d744179740ae3322fc4da9bc923793a1674289e5117e6cda742ce8513ca5ffcb8c89e3027a0e2421684ab03a2125cd319415314e1b8436f9b26b14f278c09e842d2afe4884bac94f513c25b5c1ba99faae331fe445f91b3364a1b8436f91909d0b27947429a6312a226d445f87f92e322794bff8c4516de6e14626930d266e50b481d89e326364c74b048d0b1a263c14c538e8524666b8c217828d24623c8423c911304d6405c37086df364d405e6e68ddd1b1e48bc6b6940d2bd23f844f297ff051a65bc6ad9a6303a2125c6418d0b18122dbc5fb9b7713c604f489f8c591bfe31149109759170a5c747628f9122f654349049109202e489cc7a96869e430dd44f194c134c6527c0e88497027a48641aa9779018202fc1ac8fcf07326e547909b8104d612a4d3d97590dc26c9ab8cc9e124421d3cb8c943b29b65fcc842851b2276439ad3dc1d1092e278c09e971d34f64a340e3917a9d0b26d445f91bd0dc21b7cd935b9f96de6e7a9c9c4a3272543968fd9226a82b0f541ed83beb14f48cccce53cd8db24f32c09d8131f916c6e88d991eafff5ffcd8d89e713ca629cc0b941513c6439426794f92d5a4642872c9e5282a278cc5394592ffe532ccb190e50e926c6c4f397771d0a661c1cd9040b30f5ffcc539817330d410684289e532c6074482090452c3a5fec7e48881110615a4ccb89af137e1c1cb9e5415affe6c6c4f298a7282a518c211996313ce0e6c267942f26465b7496a914531b9518ed8d81d113cd4b5687298170e923e5c14b96dd0626422492b8fcb25aa518aa0ad8a72ffe27947cb94f90f66621adecd85b291e6f62cc3cf9713ca25643a48791115a195c4e09987282a4fdc7fb928728d2234c9d096e70f9669b2c53d8a7363655aa7ffc5910e9e466c38f58a796de4c346229337370a50b498d8c4d20764c74a918c5918c26c6c4f381d1227e48bcbff8d1f13ca257c3c898a7099e53e4da8901b1bfe0a6c6c789e317ee22b47ff8d0b25de5bfc64196cd1dbe58ccadb932d2842126cc9589e735662354ae09b70a84345bc6ee922f1ab63584cb095e91fe24ce495490eb33a24c146fb98a51ada) (q (ReplayFast.packedGroup 6 0x1c7ad82c9e3027a6c12c74d8e92e56440a776cfd51ed563a6b958e8513ce0e3cc74849720464aeac74d72b1d0a44d4c7497ff0e663bb44f286570e9227841ba8951346644f42cd95929ddb5ffc9198dcd1b1e356c5b7930d188a4cdcdc2942d1906622cdc18c4d13ca63a49268c091dda2fd4dbb9ba12c124464b95922f1ada4cacadd913f1bba2e1462c98a11a2a5324a0695e91fc24cf46858ddd1b9a4824b938ddd1b9a2dbc90498791ac235c488b8dd11bc25144cba8df326ca37bc9b18917122a43949af5727b0f237b4b934eed9d0a63a44f0972b13ce0e3c7d594f11df65ffc4f3838f092e074489a92bb25ce3bb4b6e8315071e0a8c9e884a9027a125ca4f919d343e062c11a9ba52c2a4ea2c74ce852e565ffc4f198e9083a279c1c782a329220744b6e942eb1d3278cb9589e729823a14bff838f29e263a47d58efb092e44d495d81d113c20e3c24b83752dba0c541a3935521126b34bbd81f5040a0804c328ec120223c02c74cc8331d2605c8f858e993c65cac4f394c1293e5ffc91989e51d0a0e3c151895113c2363c6ad8b6f261a311499b9b85285a622cdc18c4d18122fdcdbb98e92c1244646ee94f11f563bec5c284971b9a31647c8913f03a244d495d92e71a2a35b44e184a9062a5b74a64922f26564f44a0695bb32364674af48fef1fc2611499e96b3261e61e46b08d71222e37446f0945132ea4d949b1935f1a16489ab95c9e52e56452c97e5aefb5de0efc0879188a5fb2794a9a972b25fa22fcc0594d513ca5ffc742972b25fa0e1c15189e109560744b30873308361fe424b8939123e24cca1989b50f22698cad6871d0e3e481487391d500924434ccb88532db248b2c05c9e5377a589c8c88fafb4c6498297ec9e52a6a4bf2ca8cfd734124214ca852fd917e2794b95914b13ca5cac3fc92fd10f61ccc2cc871f24c26ef49d387452bee26447d752fdaffe53544f087f9136a6dd49178d5b188a2dbcdc28c4d261a4cdca16903b26364c7489f8c5918c2320cb66960922325cac4f28d8f1d0a0dd45c282a3070e43bc9268dcd1812342cd0493311a265054d9e932d17ea4bf498792272b76544c6b1936132c2663c88b8dd120c637dcc05936726c635b49af54d593ca5cac8a594d4b06b2e6c5cc959922121864c1a9747205e09acce35835ab3260d4aac9aa723f55356a6a972b0e66698cadc897d0e3956e64f2972b0e6656e4a2989b529aa25e4a429a6324c23a143fc9bbd10f61c7c3a2838f092e106cd50895124fa3ebc42d9b5704e23fe4ba3813f306a5a22d50c38f1f562544a5294f0ab733a1420d97ff13ca5caca6a89e105466ef4d31926112a21ccc38f81d1136a1fe43c891912c2e6deccfe8fc512723f4488695b9372a11b4bbc584f8dbe46ca8c5d10923f63f64b6a54d5936a1fe44f2972b0e66535443d85990e3e6ef49308745117e6ad49d389911f5f2544afc8faf211d53564f295352ffe27841ba972b0e662794742828f136a1fe4a6a88bf12a26ad4dba898f1322462c440980d018202fcc2792490ea21d14d8789f304ca46a492b81352f7a40bc7f79aa0a3175cac6ee8e852ffe0a3ca6a88bf1b9a363c6ad8b6f261a311499b9b85285a320cc459b83227e313462c8c612d9a582488c922f13ca1fe48d986df377a342c998932d2b76462c9198d132cba5ce490498791ac26584af48b8512a22fd486e8fef1d6e19347f089b5356a26444c789e106ea106c9268c09352a1e448c8953128663ebc1c8839321ce458492b910d244e3a84c7a95389d6f37347f097ff246627943fc91b30dbe6ef46858c83227e31145b79b85189a316463096cd1a265974b9c920930f22fd40e989b5356a27841ba8d8f1d0a106c1478b85245e49346048f331fa66f94993922707220e4cc7a9257222e0d3cc0e8dd106c23784a28980b1bda37bcb2a83f901365dfcb84824b2261462e0e989b50ff23a14bff828f117e6dd44f2895113c20dd420d972b26aa462c86e8fef0c9a6b3474080bf1d6e5de4c7d981d1d6606140c58235047643ecb769bc30432086c8bd90651fa65a9c808908504e2092cc7589f11f9210d47cd9296a9ab5ffc4f083752e561ccc4f28e85051e26d43fc94d5110a2204c06979d309e1d443a288bf2eca6ef49d39a0ea9ab22fc4f294d50ca61934a6d972b2ffe3a144da87f9356a27841ba841b051e103c8d99bbd264e54c684289b50ff26dd44f0924f0f224644a1990e71fa269f488691a710565d1c7e495311faa495c7508f8ea64f1ccc3fc850d30564b8c48f813f264e09c4a9494eb2b7e172aa6ac8bf2a3a2792a6dce852ffe27844da87f92e5605bc0b6818131f622fcdba58fb827a0a3c8c597791f8646a4c7d572b9d0a5cac4f094db13ca1d3c2c8871f2c0a55fc0e987f9070e278c20e813d13ca22fc4a889b536ea5abc7629205237e1484b5e4ec79d8e5352a6dce8529b623144f2972b13c21d3c2c889e3027a254420787f9136a6dd4a1d925f2c0a1c7aa6dc7f913ca5ffc74282a313c62544b9589e10e9e164420e813d117e26d4a6d9b7528760ee4a13908504e23e6c7e4927331d646b4c06821d35866e340f64f9b8f123e6cc11572b93ca54d4742972b2ffe278c1c3964f087610741518375082605bca5b9414a13335b46ad8c451a1648cc6899331281a57a47f08df7301637846e891171ae2) (ReplayFast.packedGroup 6 0x4a444f399f730b22784b2e96a91ab62e14bff92331a162dbc9868c452e5a4cdcdc2942d263e320cc459607227e313462c8c612d9a344c782999d1bfe37746048dcd1d0a59745c289e12ffe48cc6858b6f261a3114b969337370a50b498f8c833116581c94889e733ee616489f8c4d18b23184b668d131e0a66744f28dff1bba30246e6924d051a4bd46ad9777245e65c46c7932d2b7635b48e598792412628482e8b9b1732566430c96ca9d0b2fdcdbb8f91241261e4ca297771ac2363c6b68f48ad5304f44af849704de5aa414d92f5885a09bcc959ab331d95976bff92331a16320c94899f730b244fc6228b6f370a313462c8c612d9a344cb2e9739241261e49869337285a622c78299452e5a4c7cb03999d1bfe37746e697771b1e4bd4cfb89e52ffe3a149488ddd13ce61649198d0b16de4c34622972d266e6e14a16931f1906622cb03913f189a316463096cd1a263c14cce89e113c60744b2e9739241261e4ca297771b1e1314265828d249a2fd45c28dff092e30246e6992b1fce0304ae092c51ada129c7a48d63244e5664c5d842529a54bd66ad8d611ada3d22944d4eb0e3d6166c2c89e4b3ef3a1494884cf13cd4f3683298aea5330fec94c5291a52227943a7907d279a2794bff8e8525221d3c8a589e30b2210b409e907d12be148426684c72afe5af420886e12d3a1c7ccfb91912c0a4a24b99970725ea497c0e581c5299e1e34886849d2ba14f36abf88bf32a31b8490b55f78ff257da948d29113c25ffc742995106ea4f344f187f9221646cc7d686df0dc24642885c42d027a0a34238847508be132c26283bf07c60f9488596691e4a6a7c8db53cdaffe2784948837513ca6a54ca88733279a6f24a5587f9377a453c391859729ce40f43a29bbf23ca5f14aff92170f9a1efc49c89331f9e571ca3291d524de27841ba9278a4df49bc44092d9254a18743118fc90b4e491c41c911b1f45519614689e104de0d74a32992b2c6a61ecc6591892c1d49be3fc926f24ea26444c790ccb2a34a444da88bf32a226d494888bf0ff26dd491789e512a244fcbff8e85363237746ff8b8513c248cc6858b6f261a3114b969337370a50b498f8c4d181237342389835190654d4c458c592c0e3184c0296cd2e72344c9048f05379e61e4b97932d2f064a44d319bc9229d5e0e4f18bf7027a5e0cd5283bf04e209ac6ad97d91ac2489ccb09361266a663c7f0933d232a22fc4a894a4a32b363c88b996526c635b49af5951a37a1b7c3709b26ae8320a4ba0572da66e4c6a948d7ff25223a1426684c72e5a356c9489951252246544f28e852ffe0a3cc9289e106ea133ca0a5195a32a363c91797ff2466320c4f28e8508364a441c39925227e31145b79b85189a316463096cd261a4cdca16988b1a16344c78299712cba5ce490498791ac26584af48bf51b9a4c6c98f9607379e4cb4add924d13c21fe487784cf170a30244da88bf36ea5abcd9e922726c2445c6e890632e6a4d9c9b18d6d26bd65464f189e51d0a5ffc147992513c20dd42679414a8af0e1c20d959937ca4424d9e945704e26542b96c38708360a3c4f084a304de53fca32835d32565cb4a959bb7026a0b94c6698caa32b6ef43fc859924c26912c74c41b051e09ac17182c6a52337745b7930d188a4cdcdc2942d2636342c98f8c833116581c742841b2ffe0a3c2678b8513c248cc6e68c4d181227944da87f9245e1334263992506ea316489f8c612d9a344c7829bcf2522356ccb8932d081622fc4a89b0723666dd4c7486e10dbe4174c029739241261e46b09961266a465426787f923661b7c3709a44a32b363c8c8879136f651cc4f18bf7232a5f5c88694eb2132439aa39c8bf136a3df436f86e12322106ca198fc537d2209ca3993272a6145a65cd8b9923f618848b451959bda37bc1fb91dd027a074c20d828f2cd26a7c8ca986b21f64dac7618ec6acd30d64b0a966926d54a464f28e850ff226d420d97ff051e133c4f084a304de4a441ae992b360a278c399840b117e6c1ca7f97472a5620944168fed1f363bb2771cddd1b9a40ac77151679ac65d6c7a458e9b6ea60d2becd431283e5acc8428f9aa48b46349225289ac0a1ccc94459258db21d24abf533babd2445c7f08dd1267a514499d586f9a26503469395e930f261bc75a51059b9a40ac689940d1a4e57a48828fe11ba24cf488b92a91ae243ac6b099d130f24c147449924ac1f583c7e34ead9ae248bccb08eaca1ff159c87f4e8593ca5ffc74297d931d2459c4f1914b13c264aca3292913642106cb8c5167a8ca0a8c1c3843b3416128c20e91672bce47fc73d91a9255e5aac8a489e0afb33a14c7497d92ffe3a14c749a9913ca452c4f182a3083a04f42519aff356609bcd52835d24920edc186808721763b2caf690fb1d62514c8355a9993ca5ffc74298e93532682c399871f13c264ac1ba82a3207a128c45f89510e3a074c948826f08360d74b1a987b2b5a0e441c9924924ae632c7e5911d1f8e492c4da813b0f1e6a5c1db55ad8836128ca7f952b1fda3f54ad6868b1ed6270ca2e5a999d0a63a44f189e12ffe6a941c9828f35320d74d82830d33056c16d4c93b7354a4d54924572b86de0d3ac74d8e92e5616444f2874f0e661c7ab95d72b13ce3a141c789e329e209ac4f2841b31d21d3c2c8849703a24aecb6e9b052c0a)))) (q (q (ReplayFast.packedGroup 6 0xdd4d41574da5222784d2287f91f3a10b409e9005377a5d343fc86d9137252e4bfb8fc130ce3f6ca73874323ca552449c89330cf2263c4f9900711126b52ba6d4e52592538cc278151048e0a5cba69a311f8e45ecb6a809b0416074cab794e736fd613ec279b26b4633a1cd184f9db48a1fe494889e12f0a10b409e8791136a22fc4a7924f204a6dd47f783b9205e0994135910d07f646a49d692571f86091c7ce8fcd117e1b6492d992934c64224d939a1d273e46ecbb84f9dadaa3e7404e990920216916d2290ef1a162dbc9868c452e5a4cdc5fa9053285a4c7c641988b2c0e278c3998b8513c24a446e687f9245e515c4628389070e4494aff8dff18b25ddc89f8247269235b46c78d131e0a6f3cd67929113c20e1c46291e5048e0e2c52e838d13c6128c137835d32566f2c1db94bb009a04fc8bc95dd256a3a54d635acf9ab64cc4a0695e91d6a35c46b0996d1a4e482468f973900aa68dc1ba92ff359e0f64cfb9660a8af4a44d2289e3245e1fe48778d0b16de4c34622972d266e2fd4829942d263e320cc459607170a27846e694571bfe5ddc1239bbd1b1e574462c913f02a24d246b68d131e0a6f3c9098d5b26625034af49b7913c6515cdde8faeb6f33ad46b88d6132da349c9048d1f2e7268dc97f91090f2267dcdbc96409f5f3ebcd93521382a2278c12384a304de0d74c959a092426278c39995f4a427484cba3813507ce52ecb1a94d32f865b5404d820b03a60744ab789c329ce46f2ae8d5d113c56b56ccb88530dfe1e2cd6a5457a52269144f1922f0ff243bc6858b6f261a3114b96933717ea414ca16931f1906622cb038733170a27846e699951a3e091cb7f97771b1e515cae889e2a8af316489f8151269235b468996331a4e4caccb695bb2b6e5034af49457052e106c4f184a304de0d74a7f91ff3582534cd589a092bba04fcb6a917b013649fc0e9820b123a6d1aa2bcd5b28ae358497f8d712e72445c6e89063290e5cd49b39363136a67dc9af915326063a24b6a88bf33e5521e267900f9e9a53daafad5ff085e539c46695f5201e464428f850b13c649fc8d79487027e5072d22c9e3348a63844629bbd2cae4984d318fad0f5a1ecc7d85a45b1c20e4c4f0839124ae0e3c14b88c51bba342c5b7930d188a5cb499b8bf520a650b498f8c833116581c4f18b85252237343c889b51d2266543fc922f2ba246f4afb8d1f274e316436f89912dfe4d24d228d132c66363c693996d2b6e4cb4add8d6d281a57a47f0894f08163df48c8949b280667f46ad8899111245846b0915b209635c4c50911734ae37448a994511d1240b475158e193c6638445f9bbd1f5a595c3d987ad24c2698c7d8596d970a61e4a8993032d82412cd5158e188364a444f1873313c21e444da99950ff2574412388bf249e67dcdde9b75204a3fbcc708fcb02e66b5ccb69a6337ba3dc2cb6cfb1221a65b2c70d291136a278cae888bf129e1fe46b697771b1e3df4dde924f332a347c6858bf5190631649a48d131a4e2dbc9868c452e5a4cdc829942d263e622cb0396ff2c665c3489f922f0f220a5c5c289e131c26ef44a789b50f220a5c399908934c6133cdee996f22b2453c38f979d2f6e3f148c88979110a24e4bf6850b280665342e58fc9113222247c59146b1c346ccd8398e1274e1b7cba091911ab624bca019331113a2264444940d28e645a48ad95e918166f7c78b8d6326c2695acb6d7472cda0fe4b6a5741852e106c399974132da3f44a7555d1936a5744d3197f6aba31b648de88c711926862801c8c524b626dc1c7894f1f5a1ecc3d68791367167cedba9a08b44f553415c9a272e11464e7e19089013a464c0ee991eb58f6b1c1ed83d733e5657640f92b2b0df347cc37593397ea278c5c2993332b953fe1c394fea9c70544a6099589d231b844069274b547311462c913f35456a0ed6792fea83b128c0a8956f283a6a0c8c48e9129c5433e5fa8b6f378e433ad51daa32e71498e2c89262aa171824a8552638e96498a8ebc6df0e3952fe267838f2575659621383b9077e3bec1f78fc6a53304f40d79298a48735846b88dcd1bba3f846228b6f222e490ccb291272caa4d8cdf294bf23ad3ec68738fb0a9371fe4412949b353952e6bfb94e7297153960b394e4b25f64bc7e357dba3724f02912c74b30cd61be815986e9d233a4491297dab49f4624d278fc6b4532dbc9869053240268a45fb58bb928667f2a57cc4517ea52bcc5d533b9b9a4cbcadd8ddd245e3584a068d7126756a2e6b68dcd3516400aa67c28d2f0a60e2756cdcd1bba3ab2c5dd13f2d993a16b4f9382a20b37746e695bb35164412d2bcdcd265e4d7cadd9a56ad533114c3c951326065434c50595db0f2544c981934b35ca6572756cd611d595fde3999592a37f00ec8d1937eac0737b46f791dd30d60fdc0869602a69331145c29348ace3279c05f80c130e263dad20c9e70b3602fc0609a41211263da801d40d30d6400a9a4d049189a31849a496ccacbb3734c359a8b29d967de0e981d1236555be0e9914eb4af37746e68fe1267a695c6e88de128a24c2c8759309351655bc9065587a372561c9364f779eee48d609d9235205d4a46948956b2522279c24b89e512be67dc0e898592cba437cb4e85210e9e16444f196bd0e3e04f4216960523363b14b3891bf1f8e3f64bfb565d93ca) (q (ReplayFast.packedGroup 6 0x446499595bb2d6e31646308791227e377424b92c513864fd47f799bd13c269149489a4119065c346ff94b2b37b320cb669331337a0c4c18a831713c2091cb709a152e1a5b1cd879ad7009a09acd1359bd9bfe65b47565225913258dac00da452f7a279c948977713c23b6c6ad8247170a363c91787911ada44fc5b7930d188a4cdc74e8c590e66253c24b972d24d246d4af294bf35e20e641cb93f50952129cdd496b71bfe3df4d208fef1a165e74bbc834b263e0d8468f889d2f4660043998fcd0b2a155c3fd94bb244a66f2c00d11b2cae6004949991f22565854ad9918b0432302cad3932525e6417488c8c4d1e7e6e5c9958c612e0a4412964cb6f261a311499b8e9d20a6313481d972d263a44fc62c8c612d9a582488c9a4525fe5ce468a94c925923ab28aec791129e23c47be88fb1fde4744b1b99971112217442d90852ab23f4c286915d2daa46bc95a826b085e656a964cd0b32d1489628690c4af7b69144f397bd099e5fdc2cb8595228664a4b2b57bdb48a4a44a4c873313c25ef446088c329d6564abdec9e727de605c4e0879106260c5481183170e66253cb5b97e532523df47f7965723220e3cb7091e92f7a6c3cd2096c71f3b0ae41a753ef929e279c24b92692bca4fbc1c79912a3d322741ba9402a7df279c24b9269072e59c4c0b89c10f22253c4f392692bca486447d958f1efa22741ba919134da4fbcda191e8a9672dbc9868c45266e3a74b96988b263a581c88c8d6d18b23774d2292911b9a4d24998932f1e9256ec6b0996da27e31646229053189a3184b668d1313c22e14cb692092e724bfcacc9109351569163fc99f7348a4a44a5989e30b223e747e69225259200ec9bf960523ae6c9a912d4b325226f4c9644f9db48a4a447ce94b313c6489489f8c83188a68a46268c5918c25b34a72922f1ada56046c78b6f261a5cb46859051266e50b4c4596072726356c88c842d21de3734a5d92c91d126f4c9ce8dff32420994a6096a730dd4b2645f8f9d21de3734d2292912966278cac08d8f16de4c34622972d1a16320c8289337345250b4c4596072726356c88c922f1ada4cacadd9225227e313462c8c612d9a4cc4a0695e92aa6344c3fc944317ee1644a5a92c9048e2e0cb8598a12412544c6b08d71222e3744831995102a2226c4f18387290e5b5c92895f7255612941e89426b2a337fcca89b8f30a94b26a0695e913c64b249c98d5b288604f45fb8c8321de37346228eb513c64b24216813d070e5eec80289b51f8e6dd48dc4eb59bfe65446059b7731424824a898d611ae23ad424b8389339e46e4a7056d793c610b41c39bd32dad52ce9489a451f3a164439994b324c2054444d87f9229e4b7cab793510dc2439c9c899ff343646443c587552566431c42d8857103e206441093fb0b9a24bca68894528f5431e863945522716e7e5b78b83373e6e5a9a8d2df0ff21644465935121ce58e2cb4d13f18b2311482592ff32d25aa2a54d4a92d513e76d228d0b25222dbc9868c452e5a4cdc7ce8c591d3a44fc98f88bf2b02363c86b813d288616446b6889b136a1fe47be90ed353a6dd4cfb943f22363f4cab38bf720a6313481d8c612c0e497c6ff8c8332a25b346058d1336ee3c14de798a12412544cadb93b121ba11c4233902f27820864c5550dd9b9a6914ac08d8f1ada48bc6858b6f261a3114b9693371f3a3a7498f929121ae26d43fc889b117e3df4a1f956717ee414c626903b2c0e44fc62c8c6124be320cb668d131e0a6f3c99595bb1bba510c2c8995118166ddcc5092092a2656dca0695e91fc24cf46ff85172b5e18244a790dd1fde67dc3c890ab29824844a7d8dcd1b1e48bca0695e91fc2510ccb794cf1ab6499c6b09361303d48465c19211248611acd528d5aa7634ec46ad933aa4bf691494890d7136a1fe444d88bf1efa50fcab385170c1243b42b59b750f22164409e894f02d6497cb0291d7259646447aa87deb2a35004ca89220a1af278c45f9a450ff2226c4da8f7d287e559e2c887332acd69261328391361d4ec6d528825118a57da801c3f9313d3e76a4c9a45a5222784d22813d085a3e74462900307120e1c52e838b2f0a4ec47e69a4920063e741c488c50db226e48de5a49848e05448d4809d20e269243fc91bd36ea1b7c1db919104d64eac86b917aa0073e744629a4513c24a44bc29003136a1fe4d949ac5249e40947f79bb5309e11ac7d7584f9d22613a7d7d07f2b816ed694c824737a65b5413583f937696ca694889e1348a3e743fc89b50f22231436c9817129e3df4bbb976732526ca423884790732464492b94cf24322274a0150039f3a2314d22929120061fe44da8f7d249e40947f79bbd1f5e4a644a789b50ff22784d628791048e5e141c783910726665492491b324ae027436f821323220864a01889d20223e3cc97826b37693ebe7d7984ea007400c7ceda45354a356c948842d027a2e144f08d0b1b9a2dbc9868c452e5a4cdc3fc922f1f3a43bc80297771b1e320c828974d17ee414ca16988b2c0e4464a719767252269147ce89e12e9a04f436c89b91fea10b41dc82652f0a4ebcc3890891f86495cb729bb134c646faa71cc59227e539412392c9269235b4a718d1326625034af49a8325225394a7181512592091cde996d503a646cad41cdff1d6a35c46b0996d1a4e482468f973900aa) (ReplayFast.packedGroup 6 0x307c68f8d5b36ee62847748ee2a20b2dbc9868c452e5a69144f38edb099e4a444a78d0b1906414499b97bd1d3a622cb038dff098a132c52c913f18b21ccc6ee8dcd170a5ddc3c8922f220a363c46288c111864454a759a191ada270c38f975b348a279c6b688c52eee363c91787911a163164399894f1bba125c6e68b6f1e923cd47bd890b122e3e04817813d17ea6984d9192b5269224e46ad850b2952450c60591d51ec53d26d2289e725222314bbb8d8f245e2e144f08d0b227e316424b8c4516de3d244628791092e09bc1ae992b2e621cccbf6850d22863d8c40e915eae6342147b1914334763f2cb989b952cda3f0c48a8fc929763f547794f499ab63d249a496cd17ea318409e8c4d205e667c9794f499b9a35b45b7930d188a5cb482893371d3a622cb038d131e0a6f3c99595bb13c23774d2289e725224cc4a068f492bd235847f0933d255243acce893051bee37b41fd94b3298a2fd4c3c94fb29825e1469394d91a3d5d6e6f788f30d26302c9008c4d18c25b346898f05379e4cacadd9339255243acce893051bee3f84af4940d26625d6c6ad9aa517ea64ccdbb9aa324114416d2289e71db6133c948894f3226363cc00923f2d6e57fc5c289e116de4c34622972d1a16320c82893372f7a3a74c4596071bfe44fc62c8ddd092e37349178d6d220a3df44e189ad137a4b14ad4916107320e5c97a5105a52269144f3894f2f7a3b6c26795ff2d6e35b491787913226363c4f08247170a2dbc9868c452e5a342c6419051266e3a74c4596071bfe377424b8dcd220a4a44d2289e7129e5ef476d84cb098a133caff96b71ada48bc49187b33226363cc00923f13c2091c5c28b6f261a3114b968d0b1906414499b8e9d3116581c6ff913f18b21ccc6ee8dcd2b6a0e641cb84652b5245f48c58b6f261a3114b969051266e3a74c459607227e3164d2289e7252237347998fd337ca5a7caac8fc725e609ac626989f18c204fc09e96cd25c62fd46898c0b32d2489c7829bcf22cd462e8c589ad137a458497a518ba10a4a444f0824722fa69144f38399072e495c6b6922f0f22363c5c2894f1bba37345b788f11fde474483f918b2c6e665cae0889d20e65e14c63912b295e356c60594a8ab6b35b49178791348a279c94887b32d6e27841238d0b227e31646ee84971b9a31145b7930d258a270c9fa8fef2b6a4214bf890732256302c9008c4d18c25b34a548d5b1d366bf2bf8cddd1ada69144f39291092e4b149fa8fef2b6a270c3c889e1048e2e145b7930d188a5cb46859051266e3a74c459607227e3164862884d11321f343dd911b22d2347c69a991f25e65bfc10c8c4d333a534c630932b1ab65fc2882c8f737523fbc96295a922fa41fc8c58399072e5704bc28bf5295e344c7829bcf32d24cacbad95bb220a3da4d455aa3ae726a8c7ec90ce9ed358d46ad52f5a5e6313463096cd1a263c14de7932b2b7644146ad8e9b25ea6a2c5fa99692eb544169868c452e5a414499b8e9d3116581c89f8c59170a4bcc6268c612d9a344c7829bcf13c237746e69331220a3d2468f8d6129b23da4cb454a9a61a3114b969051266e3a74c4596071a263c14de7932b2b762e144f09331281a3d24af48d611fc24cf495490eb33a24c146fb8ded23ba62d4c8d8e87355e4174a5457f1ad9a4412adad29113c2091c5c28b6f261a3114b968d0b20a24cdc74e988b2c0e44fc62c9a4513ce125c6e68f331fa66f949798c4d18c25b346898f05379e4cacadd9afd1ab656d4b655afda9a66bf4bf84edbb48a279c24b8edb25be57344629143337a4b12ae6cedb2ace6914bde889b0f22279cae6831732a6449c1858d5b2522600c2c894b52eee363c9178d6d227e2dbc9868c45266e3a7462c8ddd1b9a5cb4c629653135a37fca829a4513ce573494897bd1db6559c18b98c52ca637fc44d879132a6449c1858d5b2eee363c9178d6d227e2dbc9868c45266e3a7462c8ddd1b9a5cb4c968bf520a6313481d8c61263a342cb03911929da4cc464196ccaa0b2e0c9798c4d20764c74c009505247e51eaa82cb6f17064bcc6268c612a0a302cdcf8d0b2ead66f62b58f4eaeaf5c14bab51479f8a46448d358c59efa5a0aae6da4513ce3b6cc01889b2ace4b7c3c8894f092e46d4af294bf35e24fd4dd48f4f1efa159ca1f8fc920e63dd4c00890f1f52242444d947b2b9a63148a358019272479276dda4513ce4a44bde97771b1e48bc6b68b6f261a311499b8e9d18b21ccc6ee8dcd2e5a278476d8d5b30020c54189992d17ea414c626903b263a66f47ce8f351e72449c6859607223265b448e970d21fa5b1acb6cdff29da4cc464193489f3b69144f38497337a231496289c316de4c3462293372f7a3a74b96929113c26004c968bf520a6313481d931d18b23184bbb8edb1ab6363c91787911ada44fc4a78ddd1b9a3e746ff8d0b2c0e446499595bb19065b34998996d1d593e764628313062a0c5c14b96e112426854b8696c7361e47a40608f9cb37b6004bde87331a1666f4d2297bd13ce4a44bbb89e11db6356cc00992d17ea0c5c1238b851b1e35b4399838f08d237fc91f91e522fa56a449c915d135a26f48b08c83259145763c8894f11e245748e89224b37b3734d2289e725225ddc6c7922f1ada278476d8d5b16de4c3462293371d3a5cb4c968bf520a6313481d931d2c0e))) (q (ReplayFast.packedGroup 6 0x55229d7c9e313ca5e149d7950729820e2424b813d258a495c7e1902f2dca0f141e79189008e650cd374fa1b55a48a2caac85711122204caa53139ea64c4a953c61b254d62e683994eb31713d2e7ed97851e963e849c05791a22e35c46b0979126b565a64f18937134a65a28c2c77737354a963a2872d0e3d6a5645a89930ff24eacd4a8f9723ca1f343df87b3126a24c4873963b2afe26ac3a291d529ba220495291852a8a169c2da91d6b57b026c10c9a5d2ed1589e8c896269df34644ab057db8b5a5fead99c73b366565a62af901d3056421ab95c28d06b25caad5cdab910696ace14c9ab2ad974464a5d55d993c61cecaec53cf8a164f3a979d2f337094466d6991c2b6671aa42869b32a77b22649de4eaf8c9e2704482894f115a51a29bbc9e518164dda8e5daad288a48a2db9c61d36e54bfe5b789e1170652d497f5377a8864dda96ec65125b96a3e0a29a8eb56b279c4da88af13261fe4d5a5bcfb2e24cc4981934b2d666722782d05718c14e76ce49446a36b1cec3209076aa17542c4f05b73a00e6dcaa3ad4751f89697e45f8f7ca7d3270432b874927d144464af87912f321934462911134bd40ee44d9952b6e743cc41b4ff9915a4bbad47c137351d3b6eb6e9490a523217494857df920a5f7a9ecc9e111264f62948c55d10614a8e0fa92a2b48b69144f381d1252269144f38edb1ff252d45b7930d188a4cdc5fb9053285a31344f194c1092e3734b969b7318b255ac81d913f18c2377498e8c832d9a58248da84cf1bfe35b491797771b1e4e74c908d0b1a263c14de7932b2b76472c7578dcd348a279c76d8ff9236a5ddc6c7922f1ada31145b78bf720a631349869337285a6dcc81d972d263a278c641913f18b23184b6696092ad6133c6858d131e0a6f3c99595bb1bfe37742328f4f22326a942b38e871ab65b2a757ceaf04320874cb491ad17065b2cc958d5aa73b69144f392911db646d42659b7313c610b424b939d22324b14bed8eaf043245ec9489a4513ce3b6cdb991b50996278c216939d2232125c96297db2ad6296488a97771b1e48bc6b684cf1bfe31145b78bf720a631349869337285a40ecb96931d190644fc62c8c612d9a58244a78ddd293e510c09e8dcd04d63be4d5e9003313e5b8c1f68fef2cd241fcb8598a11a2a3c14de7932b2b766a2c8158d5b010e42ea757d8651d5e4f02bedc9e3085a4e74a7d813d092e5704a5d8035251606d4bed949f085a04f424b826b1df26af4c4f96691dfd5f6e8bd97db26f54466d229b730f223fe444d89e71db646d44a789e30b2210b424b84651e9e444c7bb911b0ad609acb02917b30ca1c7c2b0903d0bae17b42e6991f2b5e22148a187b3350d46d66228b6f1db62fdc8298c4d261a4cdca169b7320765cb498e9291348a279c7fc89e3190644fc62c8c612d9a5824ab594c1085a510c6b691b506160c5c18a9023325a64346ad99211b1e5c2c7e59119273a6284a388d15226a53246ff960b1d5946d64f38791129e16444f1842d027a125c93491b52bca6ea49fa90031fde3d3c88d856b1d8a3bbc8c88f752eb24e1c9bf803b2e113b164f38497236a3d3c88d89e3129e1e44af29ba927ea3fbc94c8591085a04f49ce8fc72e123b1481e96050e3d51c644d89c308d2467c7a7911310b2446c2b5826b228645ec7be9471323d400e1359002b6e74a44d228edb1ff2279c3a58591113615bcdb9942f24c63d048df88c507125f94546958ea37f279c4f18591237e468c7bb558f8ade226cac78f7d281d50be4f389e3298204f424b9785285e133c52c91bf36720e24d0493af32465382a17c9e7285e4fbac91d9231f853fe6d2289e71db6278c94889e12a0e3fe27bbc13d092e3b147bb91129ff34a44d2289e71db627844f194c1085a04f424b949f2f0a3fe452c84cb26920e249d794fd205e3f0c92b96e537624dec01d804726fe08d49f59aef2ef94d269489a4513ce3b6c4f089e32f0a5ddc6c7922f1ff2133c6ff8a5916de4c34622933717ee414ca168c8331166e0ca6094431b9a6ce462c94fb29b24d247e192571a3e548cb72992b3316356cb19902b265a56ec6ee930d188a4cdc829942d31162e144f08d6d35163b8c8848ee920966282d9cc94f302e6ce4462958f2322248ad9cc9c1129e1e444f1813d092e444c138826b37d26ce42cb91bf234648d4cd34ff9b48a279c76d89e325222784a179291348a3b6c4f389e313c23fe46ff8b6f261a311499b8bf720a650b4641988b37065e14a6084971bba4fbc62c992d29f664e4123992b269235b4b3895e52dca464ca918d5b2eee4dfc81591191b1e00ecb2e542f9e9650ba9f7c9e72f0a4fbc18a90892b82052c9d64ff993c2278cbc289e7293e5304216813d092e6f4c1c78ff902d66f44962926904d65efc21b84411e220c5484489f1359a47e41b8819f0342561c7e34edbb48a279c0e88edaaa0f5e14a8357f78b225fda76dda452ad63b6a7a5d3af1e953b6ed2289e71db6296488292df32264454cde9142b22769144f38edb099e4a444a799131b1e60048f2923f12465adcaff8b6f261a3114b968d0b1906414499b97bd1d3a622cb03913f18b2441486f8c0b2402313463096cd1a263c14de787330b221c7c3aa874731b237fc44d90071ada57848c88f75204a26b47df947b11024b2c95297330cfa19d43df8f7917ea) (q (ReplayFast.packedGroup 6 0x66647e587b30a3e50cc3ea89e3113a486405f9938b33342b43fd87fd269268247ad9073228643dc32997812136278ca8396f4a15b4d24d048791129e3d6c8568fcb0f66147ca1987d513c62274a7d9329017e64e2856da09269242b42ca859b22864e74d928791129e3d6c2af8731053646447e794bd0ca6645cbc0909b027e278cbc2992d085a4ca4ccc9819113a076cae09b6f0a325eba856da09269242b4dd888c30d9e5e04ac79922b7636ec43689143242d6ec6398871c9d5b1e44a7d9329113a1f54ab59840a86347a490c50ad8f5a60f2a38d785327160fe87b983f1e4e51c2c1fd4fd1f2e60f29a4da09129e347c7ad922f1ab6320c6c78b6f261a27946049b8533463bacc45966926925eb43d994331a162e144f18bf72dfe6ddcb4c9bcf288e6f6c8e799612bd23fc4c3e8dcd33ce445c6b68d70a39f3164bba91cf327d4d2660499a316de4c34dc28eeb1906622cb3489e53412347c62c8f5b245e356c6c793490fee41ccc1f88c3297a43dcbc08b851b9a2fdcb4c902b37b656ec68594471ada5034af499e7222e35c4bba90ad327d4d2660499a316de4c34dc28eeb1906622cb3489e524ee682468f8c591eb648bc2af8d5b1b1e4d242c88595170a450ca7e8dcd273a6c9490b965f1a1652f4c8b97812dfe2fdcdbb96992e42511cded95bb286235b4a0695e933ce55ac37a91172712421c6b889ad11065e1cbba54319812279462c8d8f16de6f94a1893591ada3ab29cec6cf242d45a66e68b6f29923f8488b97231ae24aa482c99d1278237bcc5a9169355e3a2482e939ca9fb3e5c87b94eaa69327949a494fd0da2450cd9254fd8e621c729a4c7ad30794fbe398871d35ea1b3c36894e19182485ac91c7310f22253c7ad8721324602fc06095c1092e4aeac91d219113a1f5434881d12dea64dc46293f4b413253c7ad89e10b225f54d0492cf2ad66102d04c9e12f5a1eb4d3c57d593c241f4bea5b3991024feaa07d0bf234765fc7e24fadb35e3eb4a8a568b8bb2178cd9f968ab22b278444d9182b07f41f4c1f53e18f224f82c5cc9a50abe1cc483998b91f8a587488d92eb1f926454c8f558fb25a278a8dfd3132fa64b027a0c89d21d1415e83e9190a7131e448959190a0cf3fc498750b1ab8242c48339388ad2b223cb4a58b79a3e2dbc9869053316e548c992988b2d82415aa17cd1f328a342ca2358bfabd235c47f8911726726294c5f5735a0ca67e4232966cb3f341940a299f9042143be45689510ca655f446a96e2aabf6e94aaf5307ab7657a498353679bba4d9c8779734a2c7651499594472b1a56448b196cca6ff3df4a015791859e5e4a97cdad31f1d45468a889e4a193254445690c8ad3330245b79b77370a2794ce4941f2d316676b23999d2b764ce491792f8ad3330245b79b77370a3164b4c99c91f423c12987d30f2f214e1e8c89700a1ff278430390feb1e342d4c7857919b9a679a8e5cc5916de4804ce491cb33d16ebebba99e9288d4e769ce9774ae9f48bcba7593196de3734a648fe1222e5c8c6b892a92eea416485a99d126b264c49e053079fc2554c983593f96de42bcc9f9774b6df421c8429b6eabaf2dbc6e68d8f26625034af494c9222e35c4bba90b526b22e6c5cc95990c325954aa992a920b26744ab595d6a637342c6e68b6f261a62dc98d8eeb311659a4d2395bb1a3e3164dbb99c926ae6ebca23940d2bd25e44a645693acae4644b4952a78f2222644de8848a8c31434be99461254d402e320900aabaf575c9e04eefa88e5034af494c91fc2445cb918d7125525dd482c8e8933a262d49e05495abd25dd4a4a5a05b40a679a762d40d1ae257a488b99e69d5b356c8578d71263257a4d4099e7b0fe5c8c95499e721d552566b89117299142be68f90aea9933734a64529f8e22244494f5307a60e4f04a4a560b9256249c3dc9142a3bf61848ef54c9b0fe5c8c954905933cf67449e099e721de3774a1b5471915a485ac29c5e930a562768f58a71203d614e2f290a0a39b25442908f97239955b642d88572ada614ac82cd8f320a6292939c1d10e3e6f84b02987b2e8663cabaad17b30ea5d5296ecdf324195ed66b697b4ab3b567496e560d851a5834939836506a9651ecb89946a61f629499e92a921d667448b793c0a5f3503495495e9258643aaca3d339281a4aa4af4905925873f849e099d0b32335c4cc895e91fc24b0c954905933a2651c9e05043a0864be468a930e9cff39fc741989cabbf0da411d95dea4034c349009b84b73b4c84d299b9ca61737e49855be39bf26f8acf3cdf933cd48366fc920c9dff37dcdf153c19bee679a997cdd31bc14d9e6e89366a55337fc95453079bfe4c1acced99d265d5ed6bda932ea65766749955945af6a4caa996d99d26595d3ebda932ca0af415cba75863b0c65d3a9add35b32896a2e9ad8d62aabb581438e53e98d8e4fa28a3d143228d5bc61b196f0acdf45acb37565bab3a596ac74d8e92ab94a660a29298a97f52fc4f34e919d22279ab29c9b52ca54e9e9d389e6a4c7498c4f055c992725722d1ace8f346959a698e9522aa8b622cdc19522a7030dd4c725a6fa97665baca1d3b735b15ab626796ad243622dcc5e94eb0da25bccd3a9191351a5582b72c7f52e1d5f3e4d297ceb60314242889b00a5bb4b747e25b538e66164496f959d36a555263fc88b51326) (ReplayFast.packedGroup 6 0x68249a498810b222e1468f947f1a165bfc7ad84cb098a5f9cded95bb18b235b4a0695e933ce445c6b88f872ad637747f09723255243acce893c11bda4774c5a991b1d126ebaa3fdb4b1b9a62042c88b850b3651fc83994bd0ff6450c3fe983f1816668c5b7930d24023bac641988b2cd24d24d048791129e347c7ad922f0abe356c6c78731243235b444e9a47263656eca219a0517ee6004ab58d0b1bba6104b7f87d72b5e5f9cc0c97af22d226f47c1892b2c6e3ea433e8f671f9168166e699a316de4c349008eeb311659a4d2395bb1a3e3164dbb99c920565034af494c9222e35c4c9f8d0b288d6d2ec40859b28fe41cc7e787fb22861fdcb798a9f34124d241238791129e157c39889a50c7241dc0e89b4b323e270cdd4911b013a58dca5d889d21d220c4468892ab1036204a3f516996de4804a069168b1031fdc39896f30e3951fe6418b6f261a60fc60592011dd6622cd049349048e347c7ad922f1ab6363ca3f85910b2a2e148a198811b9a6814d049349048e42b4a3f98811b9a16548a18f7f1ada560ca5e8c8316de4c34c1f8c0b24023bacc458d1f1a165bfc9a49a0928861654d1d8591170a668cb34824718b23d6c917855f1ab6363cd2395bb2e422fdcafe8fef2fce5034af499e7222e35c47c39085245234d4a6287bb042e467cb585229aeea511ccf48b9b245216ac09c821736de074423295249eff16548a19656b40b278c5fa965736ee342ca5e91cb2056511c6b699a316de4c349008eeb311659a4ded95bb2e425034d5695e9298a68127c3cc5916de40b4df29baeafcf2dbc98692011dd6622c62c902b32e25b04cf45721b3462dbc98692011dd6622cb349a472b76347c68596ff18b26ddcce49721288e5f9ac40c94f0b2a450c90a855f0e6226947cb988129d61c8c49889350c72074483b86f73696647c7c389c32236665c9539006a8ff51fc36786d12286595aa3fc7310e395f9ec9f8ec4a15b60fc60593493412253c2af8c831b1e1cc485685910b2a2e148a18d6d242a5f9cc9689e3263624dc80589a51f2e5914a3f8f7f2fb55f9e85685951ada16445c2859b307e302cd049349048e320c6c792192fce486444e8791129e3d6c2af87312f0a3ab414d9191303252f4bd79085210e467cc889992afcf227498d91431eb6157c39889a51f2e5bcc7e2863903a241dcb7a97e7323d48563679214a637278c5fa931aaf5f5f4cbd750adb07e302ccd18b6f261a48047758c83311659a4d049349129e3d6c9178d5b1b1e1cc48568dcd2a4e64b46b689e317ea691cadd8d0b2d3e4c6c5c294950f22226cca9894f351a17c486587d7291240d2a4ac7210d9e432cab59840aa4f4d24d049527292a1b3c36891432cad52568a789e2a637342c6e699a316de4c349008eeb311659a49178d5b348e56ecdbb8d1f1eb6472c98d9331288e6ab4a22940d298a5252b4fcb6f36ee4c349008eeb311631647ad922f1ab640b4ab3969f170a3d66ce495d6a2d357a48b455278e62157c4a787912a4e3d6c7ac94bd210a51c40ed80bf1e3d3d664a78f5b28e23f3405f91911d59549ea938f58a15b68249a48247129e3d6c2af8731115a26947cb96f30e426a34856992d13c624dc0e891b52206678cc5c9b4b323e60c48429a00a15b3e5cb7988ad0f22253c2af87311eb242b41499927212a62e444e8fcf30d142b67cb96f3134a22b4bce888503a25feca5e98b89eb33d441b2979d05361f6c7aa8f59259560fe9a48791129e3d6c9178d5b1906363c3988b6f261a634c6858b85307e42b42cb87b32ea2147ca19871f0faa61f4d6499af13c62fdc34988431b9a414c6b696bf316e691cadd956b36aa3ea494c997b2dd54a6668f8b6f261a414c775988b2dfe510c6ad91fb20966724de79447281a57a4cf391172532611a856d83f0ff61fdc85698d3170a342c52c9a092692091c3c8894f1a3e3d6c9178d5b1906363c3988b6f261a41ccb7991431f9e52f487b8653322e5e0484d936d2afa373409f89e317ee6a3421799592886414c89596e31dd65afc421988b316e1f5c6b696ff1f52691c8fd95bb20966724de79447281a57a4cf391172a0e56a48be9546b07f42b4c698a5924ee68249a482470f22253c2af8731307e4e747948f271e56165c3d997ed2ea2147ca19921734764efc952871f03a21f5486899af1f66278cb99889d11125d2c8798fa720623ce4cb591d5110651e4a53596bb5724cccb158349297609c4bae809d32d63fa47619246a06342148439333110640c49a79890a73b68249a4983f215a296493b894f0abe4fbc2ca9a3b22864e7490b965f1f9e52f432999172f0204fc4f19999210a6564b71900312123e947855003a15a4fbc2ca9143273a485cc8b813f34124d24c1f9a3b0ca6253c52c8fcf2f02278ccac96e3200652f46858d1f19062dbc9868bf720a63bacc4596ff31a62e14b5f98b70e621c8c3468c1f213637341238f5b245e356c6c7988d20966724de7944737b656ec6b6940d2bd2679c88b950722fa611acacc151071265648f3826507a6627accccd0b1a3e320c5b7930d27de16548a192172f022fdc8298eeb31165bfcc698b852d7e62dc9a48731273a1c8c3468c1f307e37347ad922f1ab6363c8169be532e2412cded99c92b76511cbba99612bd2679c88b8d6d1ae142b69a49a090f22253c7ad90ad0ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x4b7e96f89e2b17b4d2414699a30e62165c38f89e11e262794d4695d9317a10b41b299f0b17b62f454f9170b3e33c9c794894f0f22464444d9a86ae172dbc986905b1906668c68590510b2e4d24146923318b23d6c9178d5b1b1e1cc4b85837533e22e146b69673048e015492a83652f3a64b44f18bf52bb2142c8298dcd25963bacbc9988b2c0e691cadd9a3713c6165cb0b5a37981668dcdbb8b9923961864c985255ae164d24b398f5b3346165c7e5855f23ea278ca6c8e83327159ce7ad93492e1635b4cf88b8506ea2dbc986905b1906668c68590511f960a349198c59245e356c6c789e518126e14775988b2c0e59ccd23925506ca43a4bce8317062642247ac8fcb271a02fcae089e50b2e3d6c39888ad2bb26e6cda59b2ab73710b44d2961d051a157c8428fc937366ae47ea8271357e3c8c30c90652ef6527c10b90c102fe05dccc49ba49eb33734add8f5916de4c3482d8d0b20a26e14775988b2c0e48bc6ad9a471b1e3734add8b850b2e0a347ad9a9f316a6184a0695e92aa64aa482c99d127823f84ab58ddc9eb3278c5fa924d1eb149564f28f5b26925c2c6b699f1170a0dd4cd18d0b0b2e3f2c14692330abe320c39891f524aa54f483689e317ee5ccc7a187fd153e5b942169bc32dce5e7405f99e706b2570460e8c1f32be543495d9993039641a404d95a52dfa092c254926d04e2490416b979aa0db157ccd189e50b2e54f47a196e723ea278c2168bf72ce667c45c2970b1a163f2c9a49233190641b418a90891ada570409999e7283e6dba836c55f334627942cb953d1e865b9c8fa89e3085a4d24146973337862fdccf88b852e160dd46858fcb2466320c90c80bf2b82664c83696b31ada679ac30cb6f261a6e14775988b13ca4cc4b4c961717ed5b9e4d296e730c22384be55673afda668acf8d3492e160dd4cd185971f960a3439899f106ca43a4bce80e501c60c5c189938d2ce664b44f1850b25961784d3a56738e62165cb3989e512a26cfcc718fef342e084c4e1968b287e4e0c53d8715255967c62cb92550bc269d2b39c5092ce55c2ecd189e12e16668c4f0934933e20d949b685971f960a34216990d06aa2274aba570ba5be278acf8d36d33e237345b7930d20b6320ccd18d0b20a22e0c4f094b525e63bacc459607269248cc7ad922f0abe356c6c791f513c62fdca21970b33924cc4ded95bb31a6302cc1f90b52eea6584af494c9222e35b46b8536d93c2634c4f259f193c2668c2cb9349051a576421699f10ffa2a7c8b8836506aa2274aba59f1b346576421689a513c2165c7e59349051a5874bf9990d317a0d941aa889d2ae945c64d285970abe54f44188f4311c240caabacf271e52253c3c891912ae962f62cb855f2a7a61847a19032afe727842cb89e512a21d3c28d9b3f2fe5668e9a4828d1eb648bc6ad8c831b1e1cc45b7930d33460dd4c5e88c30d9e45c42c8859b170a67c452c84cb098a4db4d35903d06b26c6402a98d5350a684c6b6960320162a7cb5389e317ea5e04afe90531a16302c77596bf36ee622c8e596072662691ca0695e9292e5ab46e69553255243acce893c11fc21e44ac187cd2c5a212a805d9f10996668c26291710b364d243988591317a1b3c1ba8d8f19060a349b6903d14b269ac1ac9b1931aa6a14b0180551ada684c8748b85297a230c7ad922f1ab62dbc986900b207201541ba828d21d2157c2169785129e62c4495826530c263b2805c9e317ea402cbc095fd20a6342c6e68c0b1dd65afcdbb988b2396581c9989a47281a56ecaf49553255243acce893c11fc21e44ac187cd2c5a2122b53d03900aa0dd414690e91186157c2169785129e62c4ae0892b361a0994b538fc702725f1c41888e129816c6687486cf297a230c2af873113ca254487b8653322e5e04d8c97d3027e278c84293eb04e2627cb5391891f326944b7153eb8dea20c28c4d18927d6041ca8859f1a692668c1ba828d22e2166c8748591170a62f4a5e88c31f9e48cc62c8f5b245e356c6418d8f16de4c34bd0970f211235b4cf8824726526a144f18bf52f02414c6858c0b1dd65afcdbb988b2396581c9989a47281a57a4a4b900b346e3e84aeb59f18d9e52f4461855f0e6227944a890f70ca6645cbc0813f13c610b4be9908536de67c41c482711f325b8cc4f8fc907f63f5483298aea017278c2af89a5201659147a99086afa75f4c98992b8b26359ecaeb5171b17a3cc4d7a58bdb17a23047979656a9b301541238375051a53ecbc292571f865364874809d22e24952c5ed6f3317968de9178d5b16de4c3482d905124023bacc459607348e363c6e695bb36ee48cc62c8f5b2396575c998950d281a68dcaf48ddd3261417e42c905e9eb36ddc7ac59e79b9a363c9178d5b16de4c3482d9051370a3bacc459607348e56ec6048c591eb6679a82dcc59227e416acf3d6992bad6d2e7ad956ab3471cc44f093712286668cda5583f98b260fada5d371129e464449159a38d9e66e2c1fc9e317ee510c9ac59e998b267a29a4cc591eb648bc6ad8c831b1e1cc45b7930d1a3e253c9a4983f18164804cd18eeb311659a4da585972f5a1ecc6858b850e3e61f4d468dcd2ac2278c5fb944336ee6724815944737b664fcadd99612bd2679c88b8d6d1ae16d2eda58dcd1b1e356c917983f1816668c5b7930d24023bac641988b2cd2) (q (ReplayFast.packedGroup 6 0x5b6c7fd89e2a0b3445ca0dd41b25524164ce893c1314a55ac6ee56db93ca584cd2288ad2db66c943dc87b7320621ec3fa956b23be43bcc1056dba45e584c0e88d5b227e2dbc9868c45266e3a7462c9b8527ca66c4b96931d1a16581c4f297ff246625446049a45115a363cb6d9ba714b22fdc6419b772d9a69a4815932d352a5dcc6ee90ef254a3ffc5c28f91216a5dd4cb095e9292e4c3c88b8d6d1ae14a96b099a45115a4bbc46f88e1126224d44f098030b221d3c952871f200e5814c83942b20e615849ed85b910616a56b099a4513ca6a54bff56db9b1e48bcb098d5b227e2dbc9868c45266e3a7462c9b8527ca66c4b96931d1a16581c4f297ff24662544d2288ad22de5b6cb0989e52ffe6a54d2256dbaad63774d958d6d348e320cb66902b281a57a4a4b933925524164ce893c1320a5dd485a97390f225b6cdec961313ca2544bff9a45115a466c290985d20fa41547f79abd1e9e6ea47af88d535c16af621681d12dea4304d5e9525062a0ecc10b93cd2b816f665c29bd9300a6a4c5cd8b9937ca1efc30c92b0b5233cccd485613aeee584c7ad89e6ac27584cac985970b2a450ca4193492c26564cc2c90bf365a4e4cc205b2dac264d24d9689e12b26166c7f398590b2a165c8a189c1129e1e44216835d061609bc85f9a711e625e1424a8ea91fa23f0cb899a6f28964e4ccd69aa508de6b4c7c7813d076d520e4f194832cad69c6bd89a712cb542fe4a78595217e4644c3e5593ac261cc4ac95a6fb2de69bc84a889d2651584e9a496130b2227842cd8fe70b2a165c8a1894f242a3eb4d1d87913536091c24a826f06160d74398923f2c263eb49a4859113c2166c7f39a9b0b222784bc285950b2e450c4a7921534761e44d31849504de0c2c1ae87310e465adc4919a8d34d60b1c8c8889d297a1f5c8f9814502726004232846f1f5d6006d819ba903a242ca91fc9e3247e595c80d98012bfa18cc39196b7297a6a34d3582c72bba227495a87d71f121fa48f98fbf2cda58dc232846f23a1584ed4d961313c669d4d46914f0da21b3c77c9536ac273eb4d4d934906160d74a7d9613051a6cbcd03873134ea609ca6c873106163f4426284cb34ea609c96d9af4b65f4d24b0989e1051a0d743989b2f26f25cccd3a85df0bae54f440e88152141584e9a48fad3536584c4a794fb085a1254137830b06ba1cc438e9a75304e6344a9b86cf0da26a3446288ad0f665c4cb36961f26f25d741a496caac272784bd695378e6263444609af4b1a3253c38e98d112453eb67d6953726923eb41ae830b04de584c14682d51e4554de9a4940913c654dca8a88c504de0d7418593e72c260a34398894f13c60b549d482c72e663a4c217927f31de24a431998829f5b4d24185894f1f5a65bc14d9927092a57944914fada6922784bd6894f1f5a1eb4d3c5a9b93ca6a6c4f1978111862304a75961733995e06d9297810f661eb4a7593eeb53727949a4830b06ba1cc4d4d828d2ea23f9c1ba859b017e0304c699bb920c227949a49a9b2ea23f9c39894ab0da21b3c4569216a0c309bc24a842d2b8259b483092572162157c779978f2f223c8aba8c9e513c216447895a9b93ca25449a4830b2e526a6c2cb85950b36450c90a975123ca485c21790f70ca6645c09f826f1d366acc80496c5313e11bc97c5751b536698cb949349061665bc14c992b31dd4be6ae092f92dc56a6eb9489e526926a6c4a8830b06ba4fbc0e88fcb2ea21ecc28f961f30fa6b24cd7900904de4de409c8133057a0a4c1a491191f856a6e4f29a9b2e524d24185996f05324d0428f9095113a486405f98eea68365bcc93829905366a6c3c8895106164d0424a98ef35e244acaf280bf1efa41cca18572993c21644bea53498e624d24b9485972b254ca674080bf2651633e8ba98cf220d5ca69a498172e52278ca4191432cad5ca69a4894f2e526cb44f09785281e605c8a186c71eb61cc4cd18749300e248c8c89483275e64a2cd1d3490d8e1cc43915807862a0c4c84495c13242052cc03540fb02e42fc8c8940eae531b1cb9489e4a6931cc49a499a30b2e5c2c52c84cb098a1c7cc1392df279e6a3496d94d913c61eccab054d980aa0dd481e84c509960a342af8731085a5364132979b2f1e1784bc999f908b25cd296dc05506ea40f42cb828d0abe1cc4aec842d29b24b6c1cb9b0d1cfe09943c9979b2f1e0b342f0979320ca67e49bd814513864a544a786932d214f3e39899a30b2e1c7c5b7930d1906342c7ad922f1ab627946049b85254a1d44775988b279e320ccd187310b2e1c7438f92df13ca4a94c698b851a161d447ad922f1ab66184a5399a30b2e2794398871d0e3e4a943a889511ff261f4498893511aa3d0c803953d110253747df86eb262d529e6e694a71102220cbe88d6d20b5529e2cb89e52a7a3d0ca539b24a79f278c5fa95d9279e4934dbb8dcd1102220cce497d1266235b482dcb6f261a416c8289b851dd6622cb039bdb1b1e56eca0695e92aa64aa487599d127823f84ab58ddca94f157ca5386f104e25f2ca3c52dfb346278496f8b6f1906668c5c189e1296a165c7898c0b13ca67a46c798bd1b9a4d2414687310e3e6a3421691f506ca67c28facd5b245e2dbc986905b1a164144a5a92f31dd6622cb03933137b656ec60589e524663d6c2af91f5307e42d4bba8d6d1d89) (ReplayFast.packedGroup 6 0x46c6cb98c8323626f3a961da4727ca56ec87c9339281a4aa4af492c321d55726bbb90a913ca5724dd990a913ca5ddcae484cf37aa3c4c4f05bb393ce1b4cdd9922113c16ecedd99bd4ab930a5c1b1859b069a133c4f387f93445561685495852b9210b401e87f5051a478413896d2ab932794d3a87450fea25444f1872f309a572438e86d12c1624cc8ea855f10f65cec4cf908eab0b42a44f2958510e66c92cabd9d121d55e7e4f08363016e5e7c1604f2fa1ee60b47938f2f0b4667327b0cf613562655a7d2cfa510715d861b1803d051a5d82b3acdcd2c12691cb3a585b9bba3bba9fcc959210a216428c93f90fad548e44e888f35f14c766ad988b263a548cd23902b281a57a47f8985b2e72664485799db317d65a62e19968a7f33ccc9fc517f93ca1d3c8bf57f593ca3dacbfa9151207a4742a8dd51b27515ed6b2397b524364c1ac07c88f301d41364f286a920996b9662c9ae535bd66466ad988b205642bccc85675ab763bbe6e6902b1ddd45068a09674b6cb15b48a35083a106555a98ccd5b2662511c6ad940d26326d948b6553f883a04f4a9f94269e0b6e1460489e520ba3c14a4793569e7f27944a8989c9fbf242c7ef59479b9a5f248939946b5cb4c8460489e513c62fd4926997326ad65869179960b36f2fd4a7989e3205665c4b669303269666dc9f252f78a1a4bda992d3252c0e4c0c9a59ae51e7d41fe83f9186b57f279c45f86d324f546ae8d59abf210a6ae29b3d87f26ce4cba9ddd3bb2d8d662e68f998b285d4c2e4a7930ab01b157c2cd94eb301a5f3a9cdd19127354c2e9cd9bbd2321472e5c28c0b16de2fd4dbb89e323962792d24da492c254cbe997933d261651dc8755a819ab642bc6b89a80a8ef4c249068df333b64d92b69c5992da61bc4a3b59ed93c600ec0e492c6b4bb6974cc05449b3a2445ca2499ecb3b745bc6e65311a6224804bf05a65926e5edc8a75be7b7ce6b7ab09d61334ca69147cb981725d3253c4e088ad1256248c3d991912cb619549744fbdaf5a3e5c7e25a65b4ca584cd2288ad1f79486e917940cb4cb584cd329a45115a486ad32d613348a6ad44f19a6533b6584cc3292f30f22253c24d81d12f0a64acd2288ad085a04f4ae09b0336e1676eb0999db34896996b099a45356a584c0e889e325e6126cd328d0b227e2dbc9868c45266e3a7462c8bf720a64f94cd892ff2e0a69a44f08591296a2e0cb96931d2c0e0d746c79a45115a48bcc0196db1ada320cb9c9b1f216a4d6c146974f281a57a47f8930f222e35c4d4598c9129e1e4444d92ef0a421d3c49a9601301249ccdb85b1f98b2584c6228bf725fe44fcb9c8b6f261a4cdc74e905327ca66c4b829a6913c21644b96931d2c0e363cd228d1f285e511c9ad940d2bd23fc498791171ae26a2c8a989e1113634d4816934b2d9e6c7cd4452f3aeee4bca833d5e920cd4bceb099a45356a342cb6d92f3289e356c917984b19062dbc9869613188a4cdc74e972d263e316489f98653692581c6c79a45115a253c90d89e317ee510c82993e52d9a4cc4ded8d6d281a57a47f8930f222e35c4c78973920964ddc5cd8b9937ca6c9497792770c32188431187bf2742537495889ad2ab5513eb0996db25e6342ca278375051a0744d2288ad129e1e4482c89e30e6624dcd4987cd2ad660c497089c3375262cc46b88db11b24ff4acd9085218a15743fe96eea5c3584cd2289e3126e1ccc1469865048e22b4ad4917d21824b8483283b305860b1cb99888524fe457c31a9ae0a097320c89f8c59188a2dbc825584b9906132c2628b6f261a584c62293371d3a5cb498f8c59227e6194da49607048e0744d2288ad1a3e253c3c8921b13c62fdc82993e52d9a4cc4ded8d6d309634ccc3a991f01365b3c8be9a8f120e6ea2825d8a12e72412c9bb8fff17094166c329785265264e2a27d22f1a3e1e44a27894f2c26619412381d11ab66914456944720b25dd469a93031d1245ecc8f911b01365b3c8be97a337521eeccda50599ab62dbcb09930d188a4cdc74e9b4926625cb498f96072dfe511cba78d8f348a45bccb08d6d2bd24162a27d613227e3164622944f129e584c0e89865348a22b45b7905324022fd45fb8c0b2f0a4764d788bf717ea42042558f4ab5e364e4c968fcd35e24e22a27d3e519065b32a0dcd8f2bd23fc4a0d5b499906622a979d6db1a164bca82ccd711fe24162979cd5b245e35b45b7930d2c26311499b8e9d2e5a4c7c89f8c5913c252d45c192f327ca66c4b039a471b1e6914456921b17ee4bfcb829331281a57a47f8930f222e35c4c788c832e71676eb4286e10dbe6c9ab6dd613348a5a1437086df364d612e6c796ff32e25034af48ff130964c3e987956b1bb96196b099a45356a2794c3296132ffe5b6c2cc9a4533b6278c4a89b49115a513cba195df03a2126cd92835d10de527c265987b2eaa63cc512966f2e664de2aefd61313ca6914c3296db33b6278cbff8951369222b4a279b250f6e1ee4aef97430b32126c0e8835d10de61ecc79917b046a2894bac966f21ce5cccaaf90f4b0cb5b6c1ae96132ffe0a3424d81d113ca691445690c925de278c2179a65293e5d0cc3d98f31f8e45ecb02823530ca0c8c18f82c705ca0b9cdd2940936da42dc76b952529ea27842c8871ea81350249c090bcadb7584cd229ab52c2627944a89a45115a))) (q (ReplayFast.packedGroup 6 0xa3c96e9777099e3d8487b980d0e62510438e8f1313c2547cd6e92dd2eee4f6c7b094412c260a3c26790f7301a1cc478989e106ea1c7c3a887452f2a22b44a8855f36565bf47a88365110643a4bce98cf018202fc18996e31fde6b32d6edadd35b1547eb0984cf07460e94bbc5441915a269439889e32882532ca8f580daf42164418b89e106ea60327b0d3db2c264b74bbb830b1ec14f6eb0992dd099e27941c78fb6a3573cec7998f3913c2181c8d593db20e5682eb099a0b3562639444e90fea7b327843a793d89eaf3d5ccd45779ac260a3cbbc98392dba4d52d98c9e10b226cc28d1d5d9234541564f09613332a16444f2841b20a966aeb09828f062e41cc28599aaa0ab157c39d92dd20aa46b43748f3b1e663ce4b09828f0e9e46ac18b960cadfb269496e9613051e3f24842961d0ef20c5cb7e569b86165a6ad48cf3935214b767ad89e6a773278c11c803d27716b76b6e9adcb45b132421f9a2c9dff3bfca1b92dcab93572481189e70da6203c8d95023a046427484690a913c2634c4f2509da13a408cac290a913ca51acae4909d20463d6ca405585ab0a48dc811548193c25204189938d071e0a3c21689e1007a296418a831331825b74d6892e727a210fca81979ea13b408c84e9369204657241859584a13b423484e89e0a6d3572418b838f20460a3c4f1872f21522794b689369309a25441b18a590616505c85489e513c65724185841b20460a3c1b18317071e3cbcc1b845b2da642a44f2946b13c257241a38339062e25448118fd51e6e03f4b32911f207a4634d3a887136b95b4e8d282712da560de4f195c90e5e5b4452c9134a82f42344f0874f313a505c7899837209a07442cd9b6b0f1e230484292e733ae5caca1f99532142614c4e19bc12236517cbb492c520ea469c3ba91d10922247c41a8ee523421bbc8095023a152408c9b889e0a047572481189e7101e688a811d0a913ca2564ae4831706161e442af90230e92504c32b99413112605c4e090210b66450cb618f8527d242147d25023a1525724811830b26e22e14990855f245e3d6c6ad8d6d062a0c5c52c80b706c6363c39899cd2fc200f4cf58d0b1812320cc4295c906160c5ccee58859b9a10b4c428f5b2ad562166ee98852fc2373491790a913ca3d6c6ad99cd007a67ac6858c0919061d3c5c2932129be622cb039a472b766f3ccb994f917ed6216a6f988b2c0e691cadd9bcf32e62fdcd6d8fbb210a04f4c4285b30e4a1bc4d5c94bb33ca6e52c42d5c9061642142168315062e20e4db782712b820a64c425371a6e22792de7cd1f190642a460494df31165bfc6e689e5379e5034af48fe1267a4aa487599d1047259e49e0965530d63cccd5799c91ddd53e6c2694f90b2e1654c2b54f9a29e585c3689856a6e341f49b852c39ffa3164a6f954525856776ce697e1007a42a44f2895933ba3e5ca7c98770f661654c1e59cdab9267344f386d3101e46ca9b8d37131b5655e77f92dda5ba655ace6d5c92fc2108cb6e99cd2fc200f4a4554499dfe35c4a2490eab3bb42a44f289a51f2e677492285c3307a1eccc0859cdafc265f41389be921522794c2694eb2c2e6732bf0d0a92fc227944f1937136115f86ae497e113ce203cd1157e19a1667ac64190a918122fd4a7989e513c64934db497e1170a65ccc31988b2c0e572418b97771b1e29641858d6d1ab648bcd2399692c8a3734add94c92b925ddc4f080b714b2548cd7c90a932d20c5c3c889e524ee278c39791352ca6467ca0c906f10b6215ccc0874527f153269178d6d13ca278cc2687912992692ca2c994113824fa48429b65109953264f289e3249a30245fa94f336d265ccbf098633116347cd72944726625034af494c9222e35c4bba902d2ad6616ad40cd5b29e66da4bf0997330c6622c6859331281a57a468f9359350261fcb91956b1bba50dcdf190eb33a24b749068ded1bde4d9448b83fb312e4d8ab22d5c906160c5cb22596993c61cbcb685645a1522794b2289e30e5e65a2922c5b328f13cde79b8f3313c203f4b32911f207a4912ae4d0a92eee0d8cae4828d2e2a2794c6989e0a13b42a4c6989e4ab9342a44f295c9213a41f43a79a75306e1674a70509da1522794ae4909d362a0a6c81996b711825a4cbb98951359266bca7c8f5b13ce6eb4099803d324e69d481e990b13c267ec14c833b2c3167ee11c9113092e522ccfd928d04d63b449d196d4aee719f4c0899ccad2742a44f29b152d6e230484e89e32c2e6732d8acc8321522e149908c0913ca572484e990b29be622cbbb89e1016e3d6c1b18d8f06a635b444e922f0f226c544a8872f309a1c743689692b62b278cd8a90a913ca43dc45692170da21cc438e5b159b9a6c54bb98ddca13b42747ad89e7375a3f3cb5b88c129d542768548b8526425ddc4f080b72b923d6c1b18d8f1812279464183531ada22749178791213a46c485489e50f2261342ca982ea36346c493b90f71ff222b4a7c8935242e3e543688f5d2cbe55b485051b19b9a5dcc6ee9b153116537cb5191f0b62b6c546ad842d17ee00f485493211a3e67ac6858c0913ca581cb7f91b1348e5034add95e91fc25c8c95490eb047204f4b3c99d1251a4f0491e986aa13b1e4493b89e30e5e6134c1787fb0da23d74b2f90a1213a215c9fcd3fb203a4fe2c17d191305d432e4ac85212195) (q (ReplayFast.packedGroup 6 0x584c96e87312e524f6cce597d513ca157cbbb84cf052e585cc269073071e64fcd99879125ee4f8ad99db3310ba4994b7e8fc533264614df45b339ada5ca491797771b1e4f6c4f2997925ba5f54b0b984d20e664fcd998dcd1bba2dbc6049311261a6e147758c83311659a46ad8c590abe1cc468590f937b65034af48ff11fc25c8c7ad92771ea2655ca1b91171ae2584c20d838f249a4dc45c2895f099e0a5c9c293b30c9a3eec35296a10c764a7cb479613099e4b7468f89a333265e1cb6e83132eea39f49c6944720ea12a4ce4568fadfa215c9fd968f2e66468cb6e9b0f04e251e49768883058247549e48fdea3473d6cb098497297d4ece9ed89e52c2e613483987311f92451c368871ca70b4f6c4f2984d2c2e257c8f593851f916cceb09838f12be157cbbb8297134a24dc45696fd36664ecac9fcd6d32f25ca49178b6f27b63024988930d370a3bac96e8c83311659a46ad8c591a1643e4ded89e5249a4dc45c28f5b1bba5ddc6c78d1f17ea6b94a23993f32c257a47f891a31b9a3f84b919a811ae22e6c5cc9599222e1864b2a8efea3474f6c4f29617309a41cc39899cb1f2e468c8fe9440b2f34f6c4f2873132f143e668f988b2dfe27944af8b6f32e243e49a596c11e0a2e149f69bc0a7b74f6c7ad956aa7b7584cbbb8297099e4f6c4f19201309a4b74b0b90cb13c241cc93b894f071e61042af87310f22672c3ea87db113a222497b9385203a4994dcc8fc4a03b278c7b58fc90c9a407431d929f34561d149fd5385a0e61cc48a386d10e394f6ebbb93db2f0a584c14b838f099e05acd8792dd129e61043988791270a672c77a9328a7b761049ed89e0a4035ca439889e31a162fd45b78c0b24024c44bbb95d91eb64b746e698411bba48bc6ad8d8f1a3e5bcc64193db339641445c29561316e472c4e093df3112450c3809024a397472c62c94df36ee511cc458f391faa3cec81591fb37b656ec6b69a8126326abcd5695e930d653147f093392eea5122dbbd2dd1a3e2dbc605920129be2fd4dbb97290abe1cc44f18d0b26224c7c9928c592de63d6c4a78ddd245e356cbbb8d8f0f22320c9ed988b170a472cb7f944720565d3cadd99cb0faa22647a897c926725114c9f99612bd23f84cab9437222e35b46b857c99eb637749178d5b2eee363cbe4977532c257a47f0972332ae50dc88b8d6d1ae16e667e89be9373244bace5c7ad33955bce9ed89e0abb3584caec816b25ba3e5c4a798412eee133c398879127b62784bc299cb0faa2274994918737a24e1490159cb8f66672a9edd2dd129e4f6c96755d99f2e22b44a789a53082157cb099777099e1cc414b89e32bb2190449b96f30dee41dca8099e330625cccbc4870d35224bac7b782471f8a4b940e8991f1f9e5e7404e9a5ab523278444d9a90ae53584cbbb92dd35625ca496e96132eee0a5c18584cf06ba3af4d5889e10f22253c9ed87d5221e1b4cd4653db8e624b74bd687ad33956a363989a8d0e416696b09992b3349598eb719ba92cc547f6b7991fca5bb4b74b09828f2eee133c9ed855f071e634c4f08375321e166cbd085950b2e43a4b878313062a43dc4a896dd2ef2650c8a19b0f26aa3f3c138938d359a53acc6195291fde6c5c7c950f7a5ba5ddcb0984cf051e643cbd0831321ee0e3c9ed8f6131a627841ba859b2e1e43a41a7841b0abe417c79c8f331faa6534c759b6f094a09c4b129b0f1d9e60e474a82c2a0bf5ddc96e93db2c260e3c7b084cf1f6e278cc6989e106ea0a3cc87859b2e1e43a4398855f12a26134a75905f1ed660acc8789e327b64b74bbb9613099e0e3c7db873131a627841ba828f0b366134a75878f0b2a165c8a189512e1e106c7eb98291f7640748f59733207a247c8c69bc525663afc88f8fc704e25b62c15cfc93056518428691bf126624e42e3875136e5643e3988f610abe4f6cb0992dd2eee133c87b838f31a6643c4f09add12a21c740e9828f0f22594c8898fab0de26c2ccbd82712dfa69f484297ed30796b76c87873125ba584c1c784cf35ba1c72ce4d613071e2dbcce4905d2b32442424b813d293e3eaccb2991a9ea3449c2868f512596220c4409658b21f3d84b0992dd2eee133c87b838f1f6e320c5b79b8518124f6c398990f29be622c38f903d0e3a1b3c98696bf18b2634c4f08375170a5b446b68dcd0abe48bc6ad8d8f13c62fd4d72924d335658246859a47266256eca0695e92aa63ce47998f3b10ba47ec9ac98f11ae2445cc3f972325e2440c6ee52f193c2584c20d828f286e655cc5a804925e249b488d9653332d554ebbb8d8f25ba4f6cb0990f7071e35b47b0922f099e3edc6418b6f370a3024398990f29be622cc698b8535ca356c2af89e31a164cc4a0695e91b9a4c34b5f9609348e56ec38e86cf13c266acb68871f0ea21d143688c592aa6278c6f68def224e244cc159b391ea1554eaa989e317ea2e146049103249a25443a28b6f31e24d645cd8b9937ca585c8c891470c46450cdbd99fd1f9224e47df8f7caaa7554c6b8911730fe655ca1b91031bb943de7b0855f27b6584c96e9777099e1cc414790f7134a6034bca8f1310ba415421191ab2a3e584c2679b0b2dfb584c267962b106a5e748c2c2712dba6c3a82acf611e262174b09828f25ba5ddc26793db21ee60342af873113c6576482a99ab230a60f2789d3db2c26) (ReplayFast.packedGroup 6 0x26d4457966b3656254438f93cb0e8a1d44bbc8fd1320614242888f6d0b964efc8cc861d123e56548ea91552b464ccabbcd6132ef262547f795ceb6036aa4a8589e5261a698cd809abf348a574cc815aa9b57e691498688af2a1627940e889b52cd66cacbff9613052e6aa47a2842331fa682c3fc8993210a1574999962b04e21ddc90199032fe6547cbce96dd082563f6d5f949f2c26108c7ea9a63052e63f49ec9aff06ba0c2cc9591812b7a61ec11a80c11f8e461cab89ba51e466eec131817f2ebe5a6a7a2dabf348a22bc4da9b2b355259acd31961313c61ccc8a58f45377a453c38f89e1305a25fc4bc87450ea26ac4c098883110229dc88398df369a1ddc34594cd320563f63fa887b357e691479c8f3b30254fb61c79936a61b6afcd2288ad2a162794d5f97ff348a4c349f698fd0a323cd4799995512be1e44b0997a12f2e3f3cc4a8f9724ee3fbca7588f7257264647ab57a1aa162794d5f97ff348a4c349f698fd1e6a3ccccaa895f0f22584c14b97a11f2e5ddc93b97ed2a3e5e74880888513866ea4895991937ae3f12c7ed8fd357e69140e89613052e22b4bbb9b2b2a3e4214823831706260c54bcb9677312a480c7f78271204a4ccc2529b16a08f63f4bbb951f357e69144569b2b03a20dd4b0984230f220a5cbd0979d069644048238885018202fc4e193f52ff66aa48958fef0ff641cc9489895232209c4b8395ef05a20b0abcbd6132dba5e5a9f6c9e5357e5ffcc7e9a4513c26cc42c8889b27da14843a790e3274258042b588ad24ee6cac8e69057366a5d4cc3958fd83a2584c9eb98fd07460e94b4d9b30a61b2dbc9869abf188a4cdc641950b370a6e0ca16988b348a2794cb1913f18b24f94b66960912be1e44bff9233181237748b789e317ea532c92698fd1ab648bc8159bdb36b222b4bbb9277365624dc6c795951ada5034af48ff12672678418b94d71e764fb48fd8b852086342cbba92271ae264149af91172e8a655aa6bd085357e69144f281d112be5ffca6b9aa9256226b43e287c123b643c4b0d90a4b3c30dd43999613052e6afcd2297a12f3a0d2c44280c1017e67848c39ba922016d664f2873312be6afcbff9a4513c2164444d93ed36b241f4b4e90e325623d7c3df997f28e963f6d5f9a4503a2584cc7e998527ae444446283a3074a6aa4b4d93d93415542eb099abf348a542c81f89b5115e6994bc2894f204e5e9cda08fef120a6254844981708f6552483f5817b57e69144c987f9136a584c14b8fb737ba5ddcb1d9ab12f3a5fb44429812b4cb6afcd22903f34c669944f1507f88d641fa81fd03f302e2704d5f9a45115a584c14b8791129e3e5cbf299292f524ef4bd88fef29d63f2cbf68ed50aba45d44f1816b312a42241c79a4933e940fea85903f33c6584cbc29aab1fb9678ed5f9a451f2e278c399893733c66afcd22903f2a164aecb0989e3115a253c49b98310f220c541898317052e640479d98132ca65c34c7c92571e8145d6d5f9a450e6624dc285959522ea17427eedb3b2111678ecf18fdd27f964061239abf03a26914b09990127423f249dd9ba92c3a0e94c475901b57e0744d2293a11f926404b315873b57e691495897fb1f92476c3f19872aa176afcd22961313c2542cb4286df0dc23ef41c78fb6aa176afcd2288ad13c2584c14b87912a160744de9894f13c2226c3c89abf348a22b4b099567207e0c5cb2998f8b7a7278cde9842302d640fc1898315071e594cc86813d2bce6c3c81296f9006a4a2c1358fef22360674b84503fac2652fe24b94beaa17278444d8591357e69144e098172a1640fc931851d274a5f7cbf587c325614aeeb099ab1357e126c1859a4525766694ce989e2b1fb584c2cd859931f96afed5f971f25ba5ca4d319102ae3f584c26789e7136a5c7a96edabf2e524b743c8961334c616542cb984113ca257c1c7914330866104b94859523e2584cbbb8297190627941c79a630b3635b47ad855f0f222274a58970f21d253f4b6e9b0f04e26fa441c94eb107e44aac21d653092e074489a8f7d27126e2cc21919ea9fb3d6cb9492dd13ca53f46e697771b1e48bc6ad8b6f18124c44dc294df311659a4d2395bb18b216445c285970b2a278c5fa9ae5249a6134d409147173647ec2d49828b0835ca42ca9a632c264b743c89841129e49ec44e87d5123e464424b992d297d49eeb09838f2eee49ecb94859b052e52c41a796e106260c54d87827105726fa487096c6b25b3f3c398927b2c260c4c18a992d2d8e278cb99994aa4f75ca42c889e09eb73d6c4f397290b2a165c369909724f53d6eb94859b2eee584c26798fcae535ca44f386d30e621c72b94d613099e5ca47ad9102ae535ca49ed8c8316de30249889b8513ca157c9178d5b2c265ddc2678731052e363c96e930d32f23164775988b2faa4dc47ad99cb2cd22e14b0b89e317ee5a648159bdb071e4f84bcc8dcd2b76473c79c8f3b23f650dcb6e8d6d361e09acb599a80a86f584c7ad8497297d473e96e93711eb637749178b6f18124c449869b851dd64b74641988b2cd2356c4f18b8517ee5a648159bdb2eee363cadd91272672279468f8d0b288e473ccb095e91fc2655ca1b91171ada35c2bccd2dd0e625ca42af93db13ca584cce593e12faa3d6cb0b838f13c6257cbbb8297134a22b4bcc90852dfa0c5c24b94beac2f)))) (q (q (ReplayFast.packedGroup 6 0x278c9cb96132c7a1fe4aae8299297648ec78a8fcf12ee232c13894a30b8a6872a15c1d1285555769cb96130112278c01e9af9027a10b4946849706c60744ce09556a3af4e5cb0989e3007a6be409e842d251a125c1b188b524760744ce0971b2aad6be6d7c960534c6475ad7cdaf90dc2698caae5af9a72e6c9ac12cd6d245e6092d39c9e3006e69ca9cbd39713c66be44c989372f6e6d6a9cbd397201e133c9cb89e135f20e3c4c987f9201a6f744da97ad2c75403ed7c900f34c662ca9cbdaf9201e22bc9cb847d2dba599cbc68fef029654744f25667a72e0c54b3394a1136a6be44c987f9211249747e59bdd2c755e361c7978ca72f4e5ca5084cf37a962ce4f289e10e9e257c45789b5316664528c1c9e513c21d3c8c15397a72e6be6d7c89e11f6e27943a79a5f1d1e3a1cd229a6301121c7cb0287332bd65f327dbc4cf34c66be44f09a5f2152125c0e88e8f348a3a1cd26838f1f6e5eb4c81955c9f5742a424b81d1071e691411c841d1f5604f4a999562b4bf6be44f0900f136a0e3cd2295c908360a5c1b187f9092e4dbc8d2826b1f8e3f4cd2f9682aa7f69144f182392a7d6be624b81d1136a6914267983b016e64f4ae4829706c61fe4bbb9bd535f2599c236889d06ee1e4492894192a7641bc88d9467337e5b1cb819a5d13c964f618a993cb6b722fcdad500fa942403c151843b09560e6c26797ff016e0dd49ea89e53446278cb8b95c903a2125cc6b99c1240e5504d279089009e447c07e98e8b49f053ccdf8219349d5c5ea50900f099e5c5cbff5a23a9420a8c1cd84cf3446107476d93f0afff133c80782a307365ffc20e94912dba53dabffda63201e0a8c267839b13c627849ea89e50e9e1ccc38f58e986c663a2903c733240d403e80797ff13ca53a405b859b13c21d3cb2799c313ca14844ac96bd24425004339897d0dc2589ab27d00f2ffe53a405e84cf13c6593ca5b54e983a25ddc80797ff13ca133ca7489e10a42572414b8363069a118ccf6900f29d227848a589e4b3db278cdc384232dba2564b5e99ed2ac550d6b1f94351f8953a6d3194e903a2403cbff84ab0736133c4f1964f2852599c18a9702a9d353a40a7900f2eee5ffc267829721163f2cc8187330e3953a680789e529d20744bff84ab29ea0a5c1b197fd2a7553d6a7a93432a49403e267900e9cf7528473d8e8101766e4a9e2c9e7297e279c44796e1062a0c4c1a38343099e0e3c20d87af08261e449e2918d26e66852b7bc9e130665bdac81dbdd21cd568613582f9243d540e4f09a032a060dc488f59bf839a66facaed95d10a5465e8bd8239232e5682d11da2332066bec3fa9685083a5a5419b833f276e62a411c813d327a6ad44da927124725ba47e39aed24e2074ccdd9ac533656bb6d269aed36ea3d7c46290972ebe3f2ca2d56e9847202dc01b96e903323a7cd0952398432022491c56e984725ba475259b3894a6bec05b803d33654eded7d9a23327a62b49db5695ad2a688cd7d993d2c9e4dec4f29afb315a66347e193b71cfa677ab4adafb32064dec4f289b52d2a26d4c819ab50fea6c32b4ad69512b265f4138967f117e49d2d11d9030fea688cd7d813d083a08e4c8180b70fea5a1488d829726f627948e3964d118a3bc49249a39276e00c4a3e97a5291a25440cc918d0d5a4ae49608fef207a61b44e191ef358a6dd49389a4cac9b6bec14b87f5016e640c199813d2c9a471c8fb841d047262b401e93b72cf20664aab8ee1284e1294d835b0daa326c34ca151f7b5f6640c3fa9685132647dc99988412959471ed7d80b732060ccc11c81cf010a471cb7d9ab524e1640ec8184632dba0cccd7d95c9047202dc14b8423007a59e401e823926de58bac81c38f052e133cd7d95c9027a630424b990331ae6ba4254953ab367509c09e841d047259e47e38ee133664a32b42d68513ce201c4da954ab2876bec369823903a649c4aaa9a4cad0b5a142679652ad0b1fd4aa5590386c66bea963c0bd258d66ee0e981d133754e5e9cb9acb32054deed7d813d26f56aa67438e8d1d1e5682d7dda45356a5286267950aa6f700f4dc395c90472108c0b5819926f652840e89afb13cd49c6dc39a44b61b22fcdba54259f865094d865239a472079425281d324e14c361b18fc3297600cc77b4efb885e3beabffdabf2ffd53c64ac8928a8df0a6c146946e9df70a3475555e3a036278aa2dd8ad1f8540be1d882be9dbb3b7409d902eb473279c4dc9a38a4eb279c40986e124e9694e89f8c59188a694c99b8e9d28b55516a169544a15342a4d5f545ba092516a963c2ab02e651b2841c0b72cf13b664f18239007a108c75c8ed921064b1ab1ec4972c793b7676e95e2b48b6afcd224fab9f563beca78550bb57e6914b09950b261a6aa418983152d0a1b7c3709943261a6afcd2296850dbe542cb098fdb2616278aca1c9e52ffe650c4f18951357e4e6cd225aa9a9ee542a986d1032a17584c14b9abf348a542c4f297ff261a26d4d31895135526cc4a659b013562547c3fc89932f3a0c4c18a97972cee62549018fef04e26d34b4893330f1e20f442b990321aa646428485112f164b2abced6132a162794d549b3136026afcd22930d12a25a14bff94cb34c6074414b979d110a59acb0287172fc61584a15566bb6626afcd22961335625a1437086df13261fe4a65951f34c6) (q (ReplayFast.packedGroup 6 0x6c9c79d895f2a163cac9f699150fea4482c8ad08d32293cae4f2895f31c66c9c7998f391e56225cd9b88e90fea50fa795cf2b1e4e3ca4bdc91912a1614744f2874f20f6257cc71859f364e3cec7ea8f331e723f2ca788f291e4e4644a85851d138623a44769ae1085e19d4ba48eb91da64404ce8903aa9e353c4911950b007e0d8c217867513c608e4098928d36be555c14692faa4476eb48449223333622748c154f19e523c9c8c881d129e2231424b9b8b2d056c9e4f2895f1e4e3ca4d93951b2322638c47493aaae930d8c7e59bad21125d24d43551bb64e424c4e184cf22695686ad0951ab64f27947958f271e521d3cd93961323225ee41b1803f11365c04c6d946f05d64ea2d93db270a3a27944af874f238a3ca4793889b21564f748e49386a1571ff4a5f5b278a3a27944af874f238a3ca47939b2732ce424caed87912f5a42ac8bf93c2b10f53bc3d687b3310d53bea779433310d53be4ac88c1124539ee24b865713c239ec52c87912c42231486094ef03f2081ccdf90891f9645dc8a18f4724d539ee73d831321724dd4c499a44a6eb39ec18990b933a24dd273dce7b33a2543a73dce7b068a3aeca8593c7017a5724ae08135092e45ac0fc92bead2f10a411f96969d9b031411b823f1d994aa67f09339a6724aa49e0930921d539ee1a28e7b0626542c0ea93c69cf7543cce8c3172ed53b9e60589e521523b9ad5fcc0b13ca42a46228ffcab935724d5f5309a6124e5cce853eda72e4fb2a12d42513cd6436c8689e6adef4e5cb7b54bfa72e52fa961d397258559d69cb9674a63b4e5c98e5067a72e419aca3d397328d4aa69cb92a8a8374e5ca0d5103a72e440aa77d39729dd54569cb95149ecb4e5c7b25a9db53a279ad93db2713cd4f4e9e989e6b26f4e5cc9b58f7a72e63dac9cd397327155ae9cb956aa7af4e5c9eb56f5a72e5bd289ad397226944069cb9100a58b4e5c96250c1a72e430295fd397257d427e84f89e6a4d34e5c93450b3a72e42ca9f6c9e7099e4fb4bbb8e7b370e57248c787912dba47049de9bd50746461cb7892c708c2465adeac9e727da6f54267918f0f225b748e093bd052e3eac456842306c600f41609b872eee5724bfe983337a21104baa92bd062642249e3938f258e5ecc0d081a3232e116c80052bd93ce4af478197a304866c6a9dec3a5367547064f0842306c60a5cae49b8713ca257c29087d72382125c8cb56dd899e108c1b182972eee572411c9b872ffa02dc1a783772eaa5c72deac9e7099e4fb4bbb8e7b047200f41b1949913c202dcdea96792dba4ef476c53edaeee279c1c789e727da0c4c18b84cf1cf61e44a2c918f13c65724bfe829706c6125c20d965321826704b1b8853283212a442c885f2a7666fc84493c7261a4a044f390891f96446c4a789e3099e6f042b596e12732450c8e981a3323d4a064f09281284641e4cc08fc7207a010caa653ed93ce133c9f6545993c64ef63c889e7099e463c14b8363277a5264b518e7b13c202dcdea834f062e516418b89c1129e1e44940918721123f3c8c891e91d5e125c20d8f4d026a455c1df5459a8b245029ded3bd0b324f143fa87af13ca692ca2c88750e92603c43c88770e3626bc87886fd20414fb69f689e6a28327944af89c12281463e44d918f2a4546cebba9824a787555414b841b1d560d8cae489e304724f0c9dc8085039e5beaa12c7f9272e659ca1291b30f2222fccfb9b07136a54647f289e1016e279436f93971d22464414b8363083657c4c1d943328ce439ca9d995d099a548aa33d43328ce439c88691e09fcb5464a12829708363f944f2874f12a222fc9cb93a732ce5f04bb685210d4e415c497867327f65274446878d221a6264ac587dea0af279482b87ad0dc24d4aa8cd51918165094cca894f052e4e5ccb38363083622fc4da9ab5360e3a448d9879136ea1b7c8c898db13c202dc12395fb286646948735519a84a66544a78d1f272e22fcaf8976732ce342c94295191b1e44fc62293a71fca31646418ffd1d3a622cb0396ff2366074c37086df273646446e6892f12724b345fa96cd117e253c9cb8fe530a246cc37086df232224bc49c98bb274e4e444f9888d200d5b364f08b85016e091cdce99731ada4f944da922f321a1e44b669b752bf6511ccc596cf3256591cadd8d5b281a5dd4af48d71222e4d9c9b1935f22a65ce4c509bc722b62224a015007a00e6a72966c29706c6106c11c816b007a4b34b8d962eb0a34e5c8d99425332a253c37086df27364644c289397117e659c4a789b5360e1e44a7585eb259d53aedba82470b360a5c1b1841b2bf64694a75585193c258fc3c69851136a5be28d2d95d221a548c20591a4b2570a5c20d992b2c22534aa8cc8bf272e26d4d838e912a325ad4afc89b5111e1e44d65995d21cd3f96a1293972ece22fccb389b1237a3f94a129995362227927f2c7f9136222fc36f86e12322074c4a68fe530760d8c14b953b25a64a9c44c8791207a446c838937ea84b4e5c45f894f12461ecc3d690e7136a46f2c86d397117e659c4da87f933ee6dd4ce05967b56a691279ecf391e7a659aa03d4070472074424b9a4d2c7a53ecc8695c12849502e844940b1f854e5e9cb9af912fa1b8436f9656b5f34e5cb0995c9272e584cd7c94c734c6453ad7cdaf934c61ccc38e5af9b5f2278ca1589e523ae) (ReplayFast.packedGroup 6 0x3f2cbe299b90b2216f49e95521ac265724044964ab5530744d545083ac2600f411c836321054aa6a7789e52c265094a6351039b9a440cc3592a8ac9704f411c964b2a4153beae49b5113c253bcb0981d1092e4dbc1b1971b364a6d444f09b2729de41f44a8985d0a421d3c826989d03a242143c8889b20e644e4a1a919f10a2654c47487ad289a5fd2b8dc9e304725c6c09e9761085a00f4946955705364beada8db512eee4a149178d6d0536363ca778c832c2602dc6e69b2518125d9c62c8d0b2b924234c939bad188a347c97d8399026a44fc24b956b1ffa2e1476e92c522d66d3c6ee9321043207dc0f9988b338a5514b6796ff3316511cadd9647281a57a47f0933930d603fc8089123113a4634ad75285a50a278c09e9613047253bc24b81d106c600f421695c91dee4a3491e9562a50b5d9cda894ef2ad63774c9e849703a2363c6419613016e3734d928c0918b2254468595c906c642349428c451a3e3ff46b68e9d245e49dc3c892d73116581cb7f981d14b2132c262835327ca6c944a8874f214e6174b4e97ad01da4134839908521494f965c2932127ca67148b19447298a6d0cae59adb0d521464b21968d0f66194c81e87450fae4ea483990a51eaa1f9c01e885b27f66752a62d5bb245e35b4b0994ef2b924dbca629b2512a2584c79c91eb203e449c8c6903d35ee5ed2a62d4c52e7e591c3fd940d347657a48338fe1304a4ce4bba8f6931695cfe9178d6d2c2657249b79085298a467cb2392c5281a6f84ae090672e7e46cac0ecd0b29de584c8468d1f19065d9cd928c092b9231147fe8e9d31165bfc942960706c602dc96b8791245e35b4da8956b1bba363c6e68951069a60741a7996f2ed60ddc6ad9a472b764b0c9908b850e9e5a74ca9904d328d4b0ea7796132d2e5d9cd928c092b9231147fe8e9d3116347c685928503a23734ce292c32cea37b46f791311e664a0caac5b51a9de584cda88363016e5aec3c892d72192584c1b194ef2b925aecbb39b2503a245bc4f18239293e00f4b3c84cb1ff210bc16098752e3959e6b098363016e57244f1803d047259e45fb94f3245e35b4685908d1a3e320c6048c451ffa3a74c4596ff250a581c0e88d8f069a65bcbb58d5b348e125c9819971281a506cc129775288e67149909b69170a654c91556bb915a5adac7bc28d06c63a04b4b81d12b8263dc8609089095266fcb5d96c927525cac06280c32a5d53ee85481d1047253ecc9c98ad085a4c34dd680bd02d251b4d264e8b9d16278412380b720f2699ad92db2529de5d9c0e889512c26125ca63956b06c65ddc98a829b0f5a1ecc7e2829b364a53bc4a8961313861e4493b93890ff666f44f080b725ae5e8c8cf8f5f1eba215c42d871b0e3a1a4c34a96812d4a3ee43eb4fc5a58a6f84854849703a24b141cc8397278e23141b1956b26de531c3c892d71f8a0d8c854849726de531c0e88f2d1f9a570401994c323c20ec48b5821923861f5c34a873325113f167e286532dc65fbc3a7869513c21f5cad491c32b415fbebf78f3d0d1e14844f0993d2b825e14399957f0b5e3dcc95a4f3d8fae1a8c79e8fa923e63dac7ea95a0afdf1ccc38f5315a9de5d9c85481d1364a125cb0994c72eee363cab58ddd219237349b78c831a16347c6228c59227e4c544a897ef35924b14d2284a9094e2fd46b694f3245e4bec3c8933713c22e1474e8247016e694c82495fb2cd25bfcce296cf2656511cadd9647281a57a48338fe1304a4ce4bba91dd30d6356c01c80ff008e02349eb8f1d1e36540aaaac3632aaa42a424b936f03a23aacc869bcd22f608dc11f9ae9337e68d425484a7374a3b3490f94c304ca502ad1ac49703a24b14d1a95c1076255a2d92d4ef2c266c944f0977721196c96a779b250e9e42a4a7781d12c26231446188c12c7e125c962871f0952581439989e33182501ad92db2525de0a6c217961321521d3cc8696050b221c7aa03d71d280e6e244f18e8b009669cc0d98037084e428c947590d9d565554d2c54efabaa53bcc8681d3212646f2a77d613284a08e44f1590dac260d8ca12961313c600f421695c9027a4a34aea9b2505365c6cc869556aecf5d9cae481d1293253bc4f187492c26125c09e956b342239ec88a9620a9df53bc3d6961306c61ecc14d9b450cae2544a4c89c10f22278405b92d72d46450cb2d959d2f6251a409f985eb68b1ebcda2874921a26cdcd3b88c10e3e56ac33d9810b68b584c4f182390f5e6d148689b3734ee450cca0842f302204f49be59418f5e254449188c3368a6504db05303a6063a24ab151b39ab646cabdad6cf2f6969a6b039a69288e4d6cca290b29e3b02341b580d6aa7f278c0b5953ea55337749545435a86a2782ce2cc59338942ceadd9631ac624ce2951c135254666fadcadac9372949a6046849b03a20c9c195831924d242cc78e8f19340569660e89a58b48b691411c963d027a53040e88fab324266bc8618f769e4f5e14d9d9088b64f6c9c4f2895f1e4e3ca43c8856711365be484f98e31e7623a42679216a80f52848549406af6b5ed49cb999ca14b4294d4e4e819d023a0c18a96f0ad2f0db4b4b4edd9dba6912c4ed89d13c9445688a95d4a7db4fb4a50593db27a5282d16c24b34596eb6dd694a0b06707449cb9832b1836304a50d4a12c255dae18b976a9e7707444f2874f0b3e))) (q (ReplayFast.packedGroup 6 0x6da29dcd4bf277157cea5f95f2a55352fc9545093a97e424aa12d4bf2849659ea5f9966abab52fcaea5ab5a97e6ad2aedd5db297f52fca509051298e53bc4f25051a9424144bbb908d13c25fdcae48497294252fcbbb9051211a278414683632a4207449b7906529de530c4f29bcd2aaa3bec21298f723ca68ec52c99bd22294146ae48c45297e5ddca908c8329420744828942d13ca302cd5f95bb2ad656eca1689e520a252fcbbb94a11f2e52643c889e106c602dcd4989e336766eb496b96a325d155ae6e6956b092e377496294990f2268444f08b85026a04f41b194c7016e6e74dd68bf525ae65ccd3696552cf66f9caa25a93a94252fca4c89e1016e0d8c4568791129e5ddc49b9a9324160a6cd7092d72d4556eeab595bb098a52fc9178f651ab635b4a168ee719066afcae48e9d311659a4d2389e520a207446228d1f2eee363ca9094a11bba342ca1e99c52056511ca069067304a5dd4b678459091e5632b67d5212d9e572476e93032bc550f6a168c0b20a20744a1e9b9d0e662e145c18591092e1c7c96285f11e9d56eea5f922f1eca356c6b6942d1dce320cd5f95c91d3a622cb349a4713ca41440e88d1f2eee363ca9094a12b7652fc9178f651ab635b4a168ee719066afcae48e9d311659a4d238c0b13ca41440e88c451a3e5ddc6c79521294244fca06916f28366094d85956b2182125cc9b99c113860c54b67894f115a1e447be88fb2eea342ca7d88d711b2511ca638bf52666671442e94f2ab773734d85956b2182125cce095bb1bba270cb6787911a165bfccb8940d2bd2440c7f08e8b2672226ca1c9654ab1b5634ac896cf272a45f289fcc83285a6afcae48e9d3116316460589e520a244fc7b28d5b188a347ca5f94a1205667144a7943d373a342cd498b832dfe55dc79399b6a85b52fca775545a97e48bc6b68f651ab6572462297771b1e320caa2942d348e622cadd902b2c61414646281d1297e5ddca5094ef129e2794605836320a2296426584c508ca6e9ca1e9b9d12462e145c196b70f5a02dcc9e9b532b820d4ca6180e924b16e9e828845d098a132ca508363118a5724dd389e1327a0e64aff95c1297600cca6182bf30ea0ec4d745ba7a97e53bca5089e5298e347ca5f8d0b1906572462294ef357e50b4c4596ff2a8a414422e94a106c6253c46281d11eca356cbbb8d8f2a426e9c6e696b737c20e24ce08ddd2d9e65c4ded95bb36c64ce47f095e932c25dd4a23949933896d8edb18ea730d54146a5094bf06c6320c68594ef1dce4144d5f8c0b129e57240e8913f1eca356c6228d1f2eee363ca908e81205e4fb4d178bf5071257041cc839714c26704b4b8ddd0532530cb788d6d29322e0c44d91c333a248bc3c88c591d3a694cdce99730fae654cce285172cf64c74b3a5a2fa97e5284bbb8e8129de279453094faa7db52fca5094ef298e2792817d5c913c25a5ea5080b72eee3a041b195c114c25a5c14c803329860d3c1bb987535d20eac81754bfa97e07449f654bf892e5724a5f99d1345e2794d1f8eab099e5284d74913522f63f4caa0918f210a257cb4e5a3fab925ddc15181d1347e3b3c75584cf29420e3cb298497297e6c2c09e83132112278c9e38e972a1252fc1898315071e074415184cf361668bc4f294a106ea0cb44f0874f12a2588aa84c34f2a1268bc4f2874f35d63cfca1f550993c2542488f543fa10a50fc3e89138a31f133ca50918f233d68bed179a3f871e68fc0e893ecb47f5724d1f96df0546133c9ea89e50e9e2544a5081d1092e44d4a5f9b0b062a0c4c9519623aca64f1cb819623313a3f8ad1fc36329415b7e15184cf2942278405b97772dbe68fcc8e836727a2133cc1989e1345a0dd4a5080b703a2550475589f12dee5dfc0278fc72ca24222755ceab03a24fb2755d4a105463aaa7b2d4a104de07447b295212eee53bca8a89e509961314a63901b21760a6cdca9baca177528424a95c926de07441b5808d061642ecdd18efd1e0e61d47e39ae92c6a0bfc1d59a03094e4b12dd1d4a1092a57249b7826f3746487c7e3842537c249a2a8ac30b2a2a5bd47408399072e1194db34eab88363aaadb4d967010a4aa41c98391284a5c0a9dcd0932bb65754dba55f3abb6424caf99ab532ce53bc4f1813d083a592c1dc808527714126044964ab7b748bcded54f3a9e64124db48e8517095486a9089e31d1e3f54c4389e49fab3f549548e8f2ad6584c4f080b713821e444a7961313c203f404d8247226e57ec44e87b30f5a5a8cbd84e8fa55254845fa8fd5170a4124b0989e101fa53cc4f1922f1d1e3a1c775809b1906622cb5f97771b1e02dcda889e5181642a4d2a8247226e65cc6229a591a3e35b4d1e837106ee55acce28237047e27c48988ddd2b4e406cc508d0b1b9a69a27eacfd52a425fdc4f14fd5a552572424b94ef13ca54844f18fd52c2655ac10c99bf0e666ba4dd68ff3085e5554d1a97ad1386253ccde87911136450c9fa8f7d1f3e46447ba99b89fe7572410c84972c2666fcdd681d11fe66ba4d54823f046e02241b18e8f1d1a404c9d49083084a0eac96284a70952680c7878f4f341a55ca841d6132b9253bc10c8497337e6eb4d7489e52aaa68d4bd699bd22864792a90d52121062782a90d5c92c2608e47478e8734b25484aed96132b9208e40448e8f1d0e62b4b7d91a903a6) (q (ReplayFast.packedGroup 1 0x424ca1295d533ee6dd4af9576fa84a278aaf9d5f32ede0e441c99702a7735094ae4996713c64ee485494bf2c9542a6cb390a913c64124a9f54bfa97e) (ReplayFast.packedGroup 0 0x6ad495493b913ca5dbcae499672bb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000a090000800040020000000000000200840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000a090000800040020000000000000200840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000a090000800040020000000000000200840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 101, 157, 170, 187, 204, 207, 213, 215, 231, 235, 250] 0x400088000a090000800040020000000000000200840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
