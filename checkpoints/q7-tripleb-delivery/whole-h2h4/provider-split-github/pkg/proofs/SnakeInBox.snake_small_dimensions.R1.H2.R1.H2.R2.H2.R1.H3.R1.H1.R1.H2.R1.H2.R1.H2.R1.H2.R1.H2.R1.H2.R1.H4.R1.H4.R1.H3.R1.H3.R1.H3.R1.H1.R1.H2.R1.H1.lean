import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0x123896))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb4561234)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c66891)) (.fork (leaf 0x10616d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12e25449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x102145) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc4d82302)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc35863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d432855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5602c)) (.fork (leaf 0x16e2d459893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbd5732e4)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10c147) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121812)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xea1942a845)) (.fork (leaf 0x1722dc54839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d439855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822c456831) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3783f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc8589310)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2844e89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc157b2f4)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc31833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63cc6d8d3)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c6585b)) (.fork (leaf 0x13623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4d88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x122894)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce19c31847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2744688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1822c4568a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239464869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6565234)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a62cc49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x104a07) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x109145) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc6d8623e)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16629451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023846c8a1)) (.fork (leaf 0x10d18f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6704e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d632c5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbf57723a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118629450))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63746d85b)) (.fork (leaf 0x15226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10a163) (leaf 0xce595242)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1cc2a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1762744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba56d236)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23646b899)) (.fork (leaf 0x14622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x101147) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xca58d240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea394628a5)) (.fork (leaf 0x16228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec5989b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x104177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2cc51833) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422744a88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x10915f) (leaf 0xc357f23c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722644b889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x102159) (leaf 0xb255d2b8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda19422825) (leaf 0xd1d9c336)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1bc34867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10114b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb5563234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x105145) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744681d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11f88e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239434865)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1942a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5b036)) (.fork (leaf 0x1762d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d80a)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x15224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53837) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4b88f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcd593242)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc4c839) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc32855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b448831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1762744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb956b236)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c234466851)) (.fork (leaf 0xde19c2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44a835) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120890)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239452865)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762cc5589b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10115f) (leaf 0x11e88c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb155b2b4)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19623445883) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd159b244)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45b839) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1622b454831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11b806)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a2644a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc758730c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc05792f0)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1941a825)) (.fork (leaf 0x17e2dc53837) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xcf597242)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12581a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbc5712e0)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45689d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x107147) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcb58f240)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c2344678cd)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39452865)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43b869) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59833) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10c15f) (leaf 0xc3d802fe)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422644a889) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb355f2bc)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19626c45883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xd2d9e33a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x107607262))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722dc5a899) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xb4d62234)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16625449883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x103145) (leaf 0x12222408809)) (.fork (leaf 0x1722d459895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11f80e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e23c4580f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2ec598ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5702e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbdd742e6)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c428831) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b859)) (.fork (leaf 0x13224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121892)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc778df)) (.fork (leaf 0x1e22c456891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb8d6a236)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d452835) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x120810)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11e80c)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb0d5a2b2)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd0d9a244)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce19c31827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea35469895)) (.fork (leaf 0xf21d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb6d66234)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x108153) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43683d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10c145) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2d459895) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17a2744a88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc758723e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x6a054)) (.fork (leaf 0x1762d459833) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xbfd782ee)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15a29416825)) (.fork (leaf 0x16e2cc53897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xced96242)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21e434867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ea1d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x85)) (.fork (leaf 0x10e1b1) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbbd702de)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233448851)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2744c895) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x18622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x104147) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2944a835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcad8e240)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea39462865)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62ec5983b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x106a0b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2844e895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f2fc)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61cc29833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb2d5e2ba)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd259d338)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb5d64234)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16626c49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x107145) (leaf 0x15222414809)) (.fork (leaf 0x16a2cc52895) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc658523e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15629451883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x6604c)) (.fork (leaf 0x1762d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11d88a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1d439863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d85b)) (.fork (leaf 0x19224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc598a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e2844f897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xcdd94242)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b62744d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb9d6c236)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa25449815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x12622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2e45a835) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc9d8c240)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39452865)) (.fork (leaf 0x1a224446889) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762cc5583b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x101177) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10815f) (leaf 0xc2d7e23c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe618c29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622b45582d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb1d5c2b6)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd1d9c244)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xee19c23827) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3b47586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb7d68236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a835) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc7d8830e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21b435865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c69897)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422744d895) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc31853) (leaf 0x129822))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f636c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x122814)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61b435863) (leaf 0x12589a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45a899) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x87)) (.fork (leaf 0x16e2d4598a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbcd722e2)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x109147) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcbd9031e)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e2344678cd)) (.fork (leaf 0x10316d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca31452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc4581300)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x11a804)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x123816)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x175218dca3f14922ae218bc90912222aac19c838a861f05ac0c74309918e2dbc460430782ee063a182caa9105e2d9441643038f32289c4a142bf857e2aaa179c32115510bc60ee84c485df0eac55442ed95421d3433782e885d71e3440042e99542144c4e3867c85cf2aa40c782d90f4620d2172caa3024e113411442e384ca070c12a42e1838e18e4335863085bf06dc12c42dd93ca0b6e0ca8aa285b3210441d818e85af12c455242c9919e0b22165c343068a062215fc2bf11460b26469818e858b217c431818a85872a9410d8af3042d0b064198aa8857f2aac44f816b11450af619d833703110aee1a0833f03110ae67ae8f6c845708ac6cb42b784563652155c22b1b250aa61158d90854f08ac6c741e383c6329a152c1e319490a8e0f18ca28543078c650429f83c6327a101c20319310a761018c968537080c64a42998406324a14bc203192108161028c7a852b081463c4293840a31da146c20518e90a2e1028c7284ff002c635427d841e306213ac20f182d09be1078c1484db083c609426181ca2fda104c20917cd09261048be48417082c5ec421184162f5a0fccbc9042207e45dd424784222eda121ca990579045654c811481332a7404c408b9532022a120ca4d047b1ebc4b2423b8c2a185c55c42358f2a25dc4a342318f2a25dc3e3422d9b561ec46d6422b9b1600046c6422983222a8a113caa10d062cbc340420d97de2fc4044c56101122aaa102cc6f038e31c2101cc8d191e04a65518129154907fe63e8aeb18fd079e6548cab03cb055c55141e39936075c64e40e798ba316c5718c3281bb0374623400b8016315c62381e1001608041078c5701ce302460c8c2b0016083c0728c5701ce316461f8c411866309c60b8227180d078660e8ae1183d039e6238bff15ae3002005c22901ce083c60d8201181a08345fe820917da07940f181e703fe080c0f0800b1ed63da45be400b80162e2a0f0c1e11731080e1018ba283ff07fc5d841e783ce2f020f1c1e317a107961028bde81cf083c10080e50412082c6178c31183e30646048c0b18022fe45f38bd9045607e40f28bb917762ed45d480e7174d08ae5e485ef178908a6107820101ca310c6228c33042a30ac60c8c0b044f2fdc5f78ad317e108566198c1d15b6307a108c211174a06745d3421183ca2ea2107cc0f03aa3042100c0e5041a2fea072c20f042208040fc81e517962f345e28bb917762ed45d480e5174d08461058bda841f08245f4420d841a082c1028bdc841b08245f5420b97a6000c5ea420997c206b45f1420583c608045e741e383ce078c5df41e783fe079c5d741ff840607fc5d04203840608147b48f6716f508160058b88840707845cb420183c607e45de41e383ce078c5d641e783fe079c5cf41ff83fe08047b38f6516f108060058b8683ff07845ca41f983c607945d541e383ce078c5ce41e783ce07e47b28f6316ed07e60058b8483cf07845c941e583c62e6c0f281e71ec23d7c5b941e780162e020f2c1e1171d078e0f181e51ec63d845ba41e580162e0a0f1cb9103c32a745c6400b95322dfa004c009165a002a0efc0091656002a0eec0091652002a0edc009164e002a0ecc009163e002a003c009161e002a002c0051592001a0ebc005158e001a0eac005158a001a001c0051586001a000c0011582000a0e3c001157e000a0d6c001157a000a0cec0011576000a0c7ca9f15362ad20c6ca9d15322aca0c5ca9b153e2ac20c4ca99153a2aba0c3ca8b00150616532800a830727a400541778f8a001a0bac7c3000d05ce3e0800682df1efc003416b8f7a001a0b2c7bb000d057e3dc800682b71ed400341598f66001a0a4c663000d04ee32f80068273196c00341378cb2001a09ac655000d04ce3298006826318ac001412f8c52000a096c625000504ae2c08006823715f400341198af6001a087c577000d04062a2800281ff150c00140fd8a7a001a07dc53b000d03e629c800681ef14dc00340f58a6a001a079c533000d03c6298800681df14bc00340e98a56001a073c4f100050396277800281c7001c276800481c3001c275800481bf001c274800481b3001c273800481af001c272800481ab001c27180048197000c27080008193000c26f8000818f000c26e8000818b000c26d8000817f000c26c80008173000c26b8000816b134c00440af899e0022056c4cb001102ae26180088153118400440a788ba0022052c3c30011028e178800481430bbc002409f85da001204bc2eb0009024e174800481230b9c002408385ca001203ec2e3000901e6154800080ef0a9c0004075854a0002039c2a1000101c614f800080df0a6c004406d852e0022035c137000901a6099800480cf04c40024065825e0012031c12d00090186095800480bf03f4000405d81f6000202ac0f9000101460578004809f02b4002404d81560012025c0a9000901260538004808f029400240458146001201fc0a1000900ee04f8004806f01c4002403580de0012019c06d000900c60358004805f019c002402d80ca0012015c063000900a601a8000804f00b4000402580560002011c029000100860028027000d007e0028025000d00760028023000d006e002801f000d005e002801d000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x77453444ff905a2aa2266c1df099913f60ea858889f7228455540998ae60262156c001055913e64518aaa89ef000c29f44f590122a9a279c837155113c64188aa889df071c081435f86be2aaa1b0c36115550d961b28aaa86c70d8c5554039833a00e20c9c193154506060c08aa089db05ec550417f82fe2a82275c1c70c61085e10b8aa48433086455244e98d022a82273c67b154113963418aa089c71ffc55344e18cfa2a8226fc801154d130e0ef8a8e86472014553431986462aa2149c319155109be0048a94841706b42a541e18012135205dc2930176319462d861118b902ee261826f188e07841378c47098602ec1058c39184209b423b820d04920844247824717662b2c5da41e1986630dc0f0820a8177307405d8c1e89bb06dc141825a89b7394c1fa8e5482f305e455044d995460544090822889af144c1d044d3954604740cf819a8117022404544d187a60622267c00909a9132e4d88b671355123e2478bc684df09bc627447d88fa3cc2262c47d1e5d130e1378c50841b08345f9447788ee300a260c9d5136112fe4018aa6897b3c2c4ef8f0c832306b419d81908977394c46a8e54897335c41078d6e896f35046928d1c896b38044218e0289570e2456c839288a7114c4f28aa8894f0b2c244449b938211c2249c0cd04b506660cc8aa2863f289450f8ab8850f23444668ab884ff0e5c1d2839284eb11440a1842c84c31f6c2858800842b19ac338818a841f0a1c552420584d20942101c36f11aa2aaa100c31f155107fe33986750315078e0ce84fe8227044c3238aa081cb2a9c3e689bf1011037670083351c05002e0ff849303c6080c1048c8b040a09d4130800b01ca08041078c6b18b631b460e821501ba307c62e85af17e103765fb8c0b01ba307c62e85e31801037660c8c07182e30b461f80dd18a509861308c2704fe039c61d427584fe039c13a8c3f18aa002c636449383ce32d20ffccc9198e124c65b81ff1971124e1048c87053a0a9414ac1e71965082614a849304de315410482751881124e634826f189e311c6338c5d15ca316a137c209187a30ec10a820b83f2308a104c1f904c230a20fcc26f0926126c104820b091e07e224dc20d17e9124e23b8c04891f123c5e185251789123e5548aa3178a016c5e144879afa001c6bf44859b7200146dd44839b8e2a9c2418dc705fa3722241caa90fa23722240ce8d124a3a3a23fcaa71e06274c780447d9e5a28ac795447b9e9a077c7a7427d9eaa00247ab427584c230b413e847704023022130c27508f60834130447b88ee301a109c213154911de5ff8573180106566fd8e0f1c2238047018df5163237aa0c8c08100f5018e551819100c6065223ac2b306b911c64d88b69135911be4e089ae88db163428384fe88d721bc2a9854a88cb162c2c6818a88c71f344df89ae88c3210c553445f8fc21f941c5445d81fa063a225c94716ba2522224c89d1555086e10d8aa4888f293450644438cfe2a82220c5ff021e10ee305818e887306e40dd81888863289c50b442b8f5e2322214cad503e51096550810b033e05fa211c21f021607d2210c49f044607c220dc7df0fc6062a1f2c3e507c6062220cc431086e2ada20bcaa9124a0c8a209c85110b6063a087c5ff021e17ea208c89f1555103e24a83cf091100964648025117d103610f8218881308840c644058c42188c55c440392f225d44b98977031e187430f8ab888033b7c4bd8ee087ff26fc3ea89ac87fb154c2eb408395462aa41dc845106b60c640c8808307f7018c0c643f98fa6062a1fbc59111e90fd647288df031d0fce3ea89ac832f2bbc0cb43ef92fa25fc55c43eb864e28321f4c7d510010c7618e8aa887cf339467d43c39a6208946994349949a21dc3d6832991922cf44614307914e2aaa07fc0ff025e062a011c02315490b76551819b15e20b6a120c96916c225b2098c1310651076e31d8630813b21341e1403d9e2a076c78b402783ba2ada012c119060d008e01280271546008c01882dd007a2a8c1408240807b2aa41f38aa3007a2a845538031004e008c1a48aef01390f9e1408252878b0a0419643c38c1e24aa1bfc7af149a0dfa16ecaa3024e0a040cd424183360b740948240878328445ab8a16871b0e3458d8388877f389471d43bd9d36076474e43ad9e6e0eb21ddc385069e25aa1dccaa908a20c721d8c87310f60e221d7c54d031d0d461a88f40875b0d4479f43a792ea25cc55c43a38f4e0c220bacaa702de05d43ff425384a62c0c12743a18e9a163c2ec439f954e05640ad87fe87332a843a6866f02710e5653c8a470ed62a5209ccaa10cfe04e433e4385870a2a82187c12b061d0e463378a8113610c3e187818e869f0d3c55043878b16152a1c2c149027619ea1c1c641031d0e065548451063d0c9648888ff07150c5e18b833f064a0c821bfc327117d0c3e553830f02e61ffa187c12b061d0d6e551845105b50d6676f84171dc10d5e553880116ca1ffa1aac8e115710d4679d81dd1e790d3e09981350cf50d3636086bf03150c9e43c8326869716dc2e38600813b2a8c04e819686932a8c16d809d88a211644e38a8101390d062fd8b410bf90cfe3a6858f0bad027633789b08033006404e432d839e093a18bc8ff062d0ca6096867c864f21dc0c5419b83362a8a192c75f03860942190c5d71682)) (q (ReplayFast.packedGroup 6 0x2aa416c818f0f4613ca303c39d071503d627080f509c917e610a89ac8bef3b5c77545f58f5e27742794203840606322f9c54f0a960d442aa8295075a0a922f8c38f162a0e2a072caa705b2063c3ca80e48bdf00040c545eb8aa2082a2f2c9430276252a2f1c24f15ee0952288c511097e03f422145058a0a078a2f0c605167a17fa2e8c4df01ee13d22e7c50f0c1617722e5c9bf0b49172630485670c01171e21a82748b8b2a9c28989d109bd170e2b6820a888b111421645c19212144c2af87570bad03ee07d80f70bb116fe30485590bb5169626885a4818302f4060818888a7114c22884fe8a83073c2a045bd93ae16ee4dc89b28b732a842768ae9030116de28481e28b6b0a0412d45b38cda19a40c545b18a16078a2d7c189087216b6082813d09dd076e33481da8b57156c30485da8b4b252c4a487950c86063a0b7c94902de250a2a0c0c30a8113464bb8979031d065e551819705b50f4624c8a2b141d050633789c1136901061e884d080730104060814100710436086817e8b430acc156459f824213ba2b0c3e107be06222a3c19f034606322a2c08706b9150e24a84888a830a04134813f04b5126e337849a86030bfc18081888a7f1ea428a453d9d763b52154cead1d060aa229dce591cd914e67178e488a6f38bc72145359c0e3872298cddb1be1121e6ed8df68907121c241452f9a6e352a296cd371aa114ae6858d208a53342c6934297852e33ea0ecc1d919ad132665e8cd6898f076466844b1997a3342240c47f1dca151c766447f88fa151c768447d88fe11f42a28eae88ff120475e447d88fa0aa42a18e8488fb0a9c2a08e6e854f0a9c29f8e5a854f0a6429e8e4485330a6429d8e308533092429c8e1e849308b429b8e08845b08b429a8df2845b08b41248299054e3682116c22d1bb9092623d82490a62358a23dc45b0a5e353222dc29f0a5a34e214fc29f0a56348a14fc29f0a52343214fc297096233f214bc1e7053e339a0f3c1d9052e334a0ecc28b03ce32fa04ec90503b202721d9c92507650e1e43c8551035a1abc2b68386858f116c16341b5899206d21bcc4c706f108e62638238822f131c08b408d898e02320fcc1f90ac108460fc8c4b042211fc631428b83f20a2c23d8c4c807b00f423e4557807a155a2a7c54f0aad166e76e8ef08b2f3b6c77845919dba3bba2c4cedb1ddd161e75a8ec88b0b3ad476345839cf20ada2c0ce511ccd15fe7278e668afb393c732457b9c4a38f22bccdfd1c2515de6ff8e128aeb37fc70a45718546379a242c4851bcd08ae6ab822a8adf356411545339ab214ca2b5cd2f1a8915a66818d168017002c6794565801633c22b0cc4b051507e62b081f9184915866108c3884fb3d1413e42a59e8609f214ecf451e910a567a18f48817702ec66d424781763362005c0bb00163372104c247198102ee2b08295054a0a7405d8209191115861238cc48abb091c661427d9e8e09f21a8cf3906a111f6794847c8aaf3c9c23e44c59e4a13122aacf23098900f677f803c8a9f3bf401e448f9df6123a2a5cef9091d11de77b84768a933bd423b45479d7212062a28eaa856f3a2c15b42ab9d120aaa1dece87077a120474a43bd877a3a8a2a2c5430a8a3a042408e908a8b0ef474f45439cd6150672b853f9c8214f6716853b9c3614e670285379bde14d61168dd88547369c15144859b520a8a150cda505410a6e6d1829a8907367c14c422d854e120c2428d9d045a36ba242c4851b79120e2418dca845735ac11545339ada08aa146cd69051912e66b3828c84db359413644879ac20922153c531054e121c6af84b91ae5121e2438d808a633524297cd350a5b347c295cd090a5333e4258cce3053f333c14bc1e719750a2e630821083cf11fc0f3829f052e320462f828a83cf079c656447f989211ee6108c34841b2ed410642b99766083213ec2b904fa11ec7a9427d84fa3d6a15cc2b908fe11ec7a8447f84fa3d6201ec03d1e2611fc784403d807a3c72247c48f1e2211fc783448f807a3c6a23bc4771e1e11fc7824477807a3c6215bc2b709023a6215bc3bd1d4d0aae15584811d2d0aae1de8ea485530aa42408e9285530ef475042a385460aa41168db6855312146e242a38906374a150c2a1054608b46da42a3890a370a150c4831ba10a6e14d82a1045a36ca150c4851b810a6e2418dce85330a6414d822d1b610a6e2428dbe8533120c6e6422b84560a6425c8d7a8533121c6c4428d856e0a3425c8d78851b121c6c3426d855609b425c8d7684db121c6c242498552092425c8d748493121c6c14247848e0a8c05d8c850535091e0f38cb0842308441508299051a320a108c1e7195d08361368477041a09241088247091d11b631e86ad09d510ae10a841b0316148423642ef8fae1f743e682ef07110546258842a8207071c0a88121020511ae131811103e5077e0ef8a6b151d01ee0d6807f00f510a60e383cd020e040a059c1ad0166025403d4423835a11aa206c21f021610a42114405833a11b20edc1c703b5100e552811d08190ff64b98975080a100a091c1c7029e048c08143958b2a0ff2004c0090729149e13282de8463001411844d5889e00241d484d48a3b176459c85de82fb094457d825482f72a840bd8ae702f904c60988aa08163075405845198d0a2a821aec35d1555145600087868a03) (ReplayFast.packedGroup 6 0x46e2ec811b0bad1b2613285878386096a091c109024516167008e0310b22a9a15bc2b70b0d0a6e15b858484db09b414d4247848e33b205dc0bb19dd161e364858685471b2476242a18542187c1518de88ea70a846f2471b8542378a155ce7705551166067871a863b1164551427784ee1d7c5504083863a020a389c0d70e251cd613280c302aa16d232bc2f5066e195a2a2caab094a1512086c10d154118863ea8620856b0acc15a453f90ee14fa130c261154d0bde17b873489f313e45554485890a2a8a264c55d09911d2e5268a168e8f271c0b247438f3226fc26f473f84be106239cc3e5055914ce4308a4d0a651cd61ed82d28e6339d4155472584ce097455b472381d2177238fcaa7138e144c26f471d944e285a38dc0d103111c662898aa68e2f05940c7471587520e4a06dc0c301b51c4e268864312891c4631e84ea8e1f25dc3d3896887af073c32443d587aa0f5c0c446ff8f3217122c1c5830b090cce37f8333156d1c360f3829707ce18c466547038e0612ec555405b80b62a8a385c03b007e07c2121c6e7048519fe75b853d1dda155c1a8867f075a155424784011dcd1b2e72e83bd8d9639c41de470999be06c4670404d809601440f84047808e01340f847078bb62cbc2ee47058292063a381ce5306ea3952351ceb71d7e3b642cd854f06a219fc1d685550d46152a380ca3509850cce70083331c051bfe7018e01065e1bf655484b5154d11867008b191c050cce2308333155114ee29d82a887f31f641fc46eb95460554375423d93ba08f237dc1470296062237cc6451382250a17ec2fd15521f4455346f79542144c3af84e08deb02840c646f383da01240f946f19a4a34ea34fcaa10a261a7a0cac1950d25102610f84088ddf0ce424c84888d6f030c35b46478866191a218ca4d08611bb63648ec28dd7114411446e98ab6063a373c79b154d0c765548aa300a6114418e803706b51b9651386de8dc71d340828aa08dc31aa45168a188dbf25145a2894a8dbb04240f645158f5a145236dca2914311b66082827303d91b5e4e389b48dab0a3c11446d3949a28622e8ca4d064e2862292c4af149a2852222c4f50ba205cc0c7442f885e111221dc609087501a60f6806903e1016e02d852515511b4624b86488cdb0af430345b18b4619b429085b08d9f12641ae406d80de01b416d4665920a243c55c44fb9556199427d45f3897a17ca23fc6811d52083430f82b908fd160e340858285533aa434082a88a9312f42a4447d85723aa4340820d0c3e11f476a43bd8d020ef22aec2b90ab9120e30f84828537187c14d445b8572083422d8d508543187c15045718c3e15c2123c2b9048d082615c820883b3083415c81d881770ae405d4299841a187c15c82991c8508b615c861f041a08b214fc2b9041a0a7a124c20d0572187c1248e1c898f083415c84c688f70ae4106847a8d9b083415c845b1a950a5e15c820d052d079e15c820d03cd0a2e15c820d0515039e15c820d01cd15a600585688a9f12f42a7403d897a00f22abc4bd0aad123e25e848e8a9712f42a545879d52161a2c2cea90b090aae34082aa856f1a0473d82b68d973aa475846c99d523aca2cac5950b32062a363c90f098513be09284ee806305e4018817e8d8b053c0a981888d87049c10c46bd878634fa35dc9b7137a2ae227cc4fb16b213e235cc86d10de062a299ca27142114665508519168a110a242c19315fa066a146c61f0d023aa425e8aa51a3a0f0c2958d3b0a5a35541468533054212146f185791bf20efc707857d1c46160c71b85851c961624730854f1cea0d44155867f1d660eb476185551dae3bac2a546b784ca05f235ac1470409184662e861118b51ace60e8593183d090626882408d6313444a446ab82aa1a9e14082568d47100477546a18f2e063a34fc75709c11a7610682b9199a0a5a281c51b0a06078a34dcaa305021a6609381988d2737b47088df50d1f37546ef468b9c1a3754298468986a215541d6867e8bf3271c2fc4685818609940be467d8f9a26ba2b2c9bf1365002e15c85650d0a332c341867d00151a16123800a8d0718c465b42b998fa044c63f420d954e083428b82b88c3f187c55346819cfe193c73e467f9e9609f233ec209017519ee06186068cf3056c0b988c68cef05540ab89ac821b067c086415f82be25b2334c60b0a1e173c59b85d88ccf18343078ab88ccb2ce41834663831e147c2204661889a10b232fc1550cbb0a24129465b8c1a1d4c2ef46599542144c4e382150271077e4e181de8caf0acc1694165897e059426f46559546015c5518455024e054c1144653827e2a82169c2d305590ad615a89430ca326fc553464f92222a9a0afc15f12c9122e24584888c9b0cac0c64649895e1222323c42f156d1856140861486b33bac77683591d963b4a250ccdf035e3382108cccd096107e625084cc81cf07e407382108c67337c3468ce08c63337c0d38ce08beb17d4554462f8ada062a316c295054918ae08881ec8c53125c2444627938e26b2312c30702561042311c799137e1792310c78d0a29073617d82f50311072e0e581cd031107060df81c1031113c628f84f08c3f36643cd8d9a8233232408c88be8c3b1e644a6461b8c6613aa30cc4eb0315185e7258e608c2b0554127403980ae00e216ac2d505590cb6141832c8c27))) (q (q (ReplayFast.packedGroup 6 0x14bc24145ef8bde1162154cc3319722a84623861105511e964bb87a512dd074609e81d08bef0ef41518ed70b3610042fb486585463b5a297c62d0a5d03ce07985d690c70a0413b825690b737d44264859954a0f0c69d478395020c742b287cd0f050b7e14082de90af354c25c48559dbe25ec77047838f062a8a37ac0370de9214e674882490a3041427745f38e62397437683bd0be521367058828847708ec268484b935e2d344d94849937e15945a689ae88c71f34231484783de2b9c0f8462d87ce14aa2c2ce011c06161442a8ab8898b18b42a483ad898a0eb2422ce010656380a345c68b10511a8e51386a28fa71e643e94843944e2862344c7310b121bb476b85f79dd6152c34440339542068c019817a88f711ec24144818b121bb42fb84808927098c0e184928cbb033432e483f8a1e12fa231c46313ba2d342b2446393ba118a0a0ca8102811b5e540866f0dad20f60fd819a8c6b18d432587c483a307444034837905e14da41ac8f90fae23d2419c7db069920c66ea822c8dc32a0452686e0905f14c429a482d8f1a145240fc41b103d20ae094821a85070a0c066824e901b1434305851c8daf1f3436b48058aa60852400caa10a26271c09c47978f4e0ca213dc27b04ba095a3c4c43b0a391e1e31d842a826b2a844bc86410f8604d4113432d819a0cb2079c0f30bb5124e14484928ef324243cc84de8ebf06dc3554555807a13142aa470d937e1f344da470790c21e1a345cded1bc237d4345426f924609ba359ceeb1da61d7c34446a38f32104234ec79710010afe10e82be846734c41198d328d032cf4302467f83aa063a279c809154d122e38385dd0a2e05e213cc4a90915097e12f827904ad0b0655482c1166a13ca30fc5210b6d15561a883ad0c590cf67658ed30f110ae62aa83ac85532014359870c854f203433f420d867a1acc40287790552187c10682b9054e39b22f9c80d0d450a3619e880d051912f640286b30d39120640685f288ff2014359833d0ef211fa23bc33d100a1acc3bc84bd05723aa4340861f041a120423b447d867a2014359877908f914d619e853488b71acc402845a8af70cf42bd43bf867a0efa0ecc6b303b10a6619e86b3100a1de414c429f8d66201414f44c78d66131a23dc6b3100a11ea366c6b3100a1b32073c6b301cd0f9e40283e68ad320142b4400b900a002c6818d1886a320341a843ad901a0eb2414c33d1c41209e4028d00904b201467f4823867a388a410c1ff1369207e55489210a4213fa40ec7af12dd198e1d580cd071109262c789210b92198a116c805067a1acc116853508c20922344c80d0aae1a2240dc3c31a35205e0978942902b270433789ac9027289c0438aaa852f201435984c707ce1a0c14b45058a361412296c52d04d920463dd89ac901f26fc4d6479b82221e6a230cdeb08c237b2406cf3314b63cd219ece17067a385c4328e18867b2aac19e8e18896f34ac25b480b95022852404c5db1662177a119c233045e06320a2c1451545201e083859e900b33d40e28cf68d7b2a9468e8d290d79200e3768ed6900325dc4a547ff8a5e120a3fdc409031a02140fa47f792ee1b7a378cd070786343c37845e3850603342f147f38212040a3f5caa908a20be414947e991fe193c1c947e7819a18520f3c6b3188e18440f347e58812086a145c6b3051513966888d2509c91f8638d8df88fbb1f543ed818a8fb302240f647d3937e252a145c61105151f460aa85b48f970d343da8aa48f8f1fc43f985d68f8b19cc27547c392d62d8c4b647c184da34ec6a7406b80d6063216fc26305bd1efe0db825680970d74025836488532aac2af87be824b0494214426d8ef209b2241c779090512e63bc84b88adf1de42b7422b8ef208aa116c779045909263bc82488f7f2aac51684108f7b286c33347bb93a62a9a3dcc9dd13651ede3e68aa68f6b0a0412742d785ae08f2248c48d09221da23d9c4910999105609384148f57016c11447a184c616d23cfc9090a26175a0cacdfb03291e762c787490e811e6e25281ec8f2328ac51481ec8e0b337c34a8ce089cb0f0c69d40f581ea1c14272478b93a62a9a3c4c4011dcd03767008e0301ba19323c3ca270da50afe15f8aaa8dd300140c744fb8112175a15fc6e9057d087655588cf09f50056111821d156d003e00a800f05951abe0ab83c48d5b1ab4357818a8f0b38042098e02883b0c7420e89b08f071154554478190f628323bfca2b092a28523becaa305020554172477b8d422cbc2d547799aba09dc6ad40bb8176333466a431d863a277455445998b3216da3bbc3390c0d137613180cd029a13723baca2b144e0d82234ca2b08d228523b9cb0103d5060601581808ee3083c12d81b715490b3e16782ac8edf25145ad89488edb2a8c0a182288ed306940d08ab681630d3450c4047831a10240428047009a1c2c0584035805a00d40c94767875607341c645b5836e16d23b2c58f0e8103be550850d01dd0d5646c83548ec319042724717810e07b227dc79709f503be0778518880b031420245238a461484149425184ca030c12846e582361c5a350c55b0c1217721eeca2709a21ac437286410d410f6e1ed83dd08b11d7e773848e8cbf033432f4405842a10123aecaab06c62b541b2475b894613322b5c56b1a5234723acca2912851d5647c886911e9) (ReplayFast.packedGroup 6 0x12640e187168f97070c24c80688f271e3c28a429981861d9a106c2990a7608343c6c4bb1c551e2e72f83bc8db71aa436d43fb806e0fea3acc6450eb11d3e0cf811d033119e6551814308a20cd2134c27704d2175a1b3c085009a0d9a2fbc8271c9639842be8731056e38cc7238e5d0bed1936551813f0e9d08462ae8aa3199a335410845d580a201241af41ab83562a8a2d3c2fd02f7203c553402b834600ac0bd4595921222622b1c4d10476147c2ff44f98cce1762241cd1d0905130e6ea88a48417158c10544a199be338455184a10b4d12ce55281bd08e6085a1fcc11305d90fde53f8873088d0b1655487cd13ba0b121f3c8ff10e60fda1a3c1af08850cd60d18053032d072e22c81cb0f69077e3a88a2103bd0b1655487af124213fa14fc3390f010a1e6838aa51a3a0f0c14c426d8516157466a885309620f9c3d48d07053e09b440d852c827324941d585c8800f0be4003412f9212144c2ea4007800e236c5268861144e285a07dc5130885001e003874d027203ec1e784510cde171c0aa842d0f162a9c289890910020bb41ca812f09661f743c687930a22165444b40c1866a1932003c0fb079e0554553800706860d141a38139154a1fcc0c480c1033a1afc36087cb0fba237a003c139000e1aa2138c2c510d5001e55380070272236c1fc400781f6125c0aa8139038a0f3c46d84510cde10bc21684ab0f1610cc4ff8a0b0d7e1b041d283a9154e2a943ee84c304f2238c4da8271000e27544ed8089010e0a1c27c43f98d7e1b041fc413981f60f3c46d84510cde171c0aa842d109e2a9c48485130f16135c3b281390bce17b43c984e30cf22182267c3a9095a133a427c65715491b7e4bc89688a1b083c2864383949a285a07dc6df11d61d34553890913a21e6428984e30b1e03ec08d84d711b61c041c188cd145e1e24445884f14a6199a36fcaa711d624243a685130b1e27443cc839510be220c2d988d10f1205d436f48ed823a06323a7c7690331130e3a784c291d7195c552438b81820e2a474c6330e0a063a473c1130b3d14462888aa68dff2a9c48486ff154d238e13c864691170b243cb818e9107222c441833e8273163c3a681390f11238609487c291bf1e3428a48db954e1e6448489a50b890e0e26889490d3a0e0a07ac0f512911e263a6878891b3349414648d583fa081c0f947f383721fca2fec603168617f21abc9090a260d5a3b2c74d0ec9234e4e8863b06051d560aa842c8b4f06ac0c644c3920e130a1fcc5a712320fe43aa41a983522ada344cddf032a37ec41385751c9615ec2c086888863218421848d18c8225040a4868686370c6c1cf8328898729bc51184c289672a9c48488ba84e32adc00a827103e10a46259829109a91436094822884230844341885281f3143428e80f90a3107260e4807a919b19044bc89469197190421d48c980fa025c100423b92e625d411d48c780b601642fd48c58f621ebc10048c3954a12bc09382128d872a9425786c2916b01f404b8416842313241088824816f02dc45a461b8c96186a45dcaa70a26271c3ee84de916b055414486c891631f34410c9bf104122be69d84b89157143c30585d8915301340c648a79c1e15ea2b2c7cd0ac905fe550826302fd22965548deb096a20ba0bfc11102fd228e06e81d50f0917ce75b88271c9615fc2c185f289fb156c27e442988ca173a14ec909085109f614e827c8d032a142d38680914322642684625837a1bba222c625088a0c1a44fc45907891efe14087be913b041408148678e8a176a155ce5f0555074e43387848167074c05944dd87862a84296852b09ba0aa2443c881110d22662ad88d31151225e08d818e8903160c2404895831618f44a144eb8c6e13aa40eca4d10390a5614a82a49127116436644118aa61042436c0e7096121667078826905338fc29b46a7827e1a9a411c499010e07c2243c7ff090d124e09f84928f9f375435247a99a0e343c29488588c431ea431046a5890e213441484b51bda14c231ac1470e6917ce71985f289fb063c16484fc8c3f1a9431a456f8f9e163430f41bf83860942091c3cd037e048a150c56f054115c62b78570845708ac2b8429d86a20a7214ac351052915ee411857a90a3208c71c4827904638da123c247104d02ee05d88268973355425c482599d62092058ca8101611f2e0e287ca8e6b06e442846a38d462aaa36bc9dd0dad0b5e25782d6880b02e4202471381be1c4a32bc1b70e6910763dd841c87970f2c32b45b18f9e16c2310c86d0c410456089811489cb1394552488f822621d23b3c339073a17c204ac0950ecd2236444818f09a208d409687c2911325e432587c2910f0ff4268855b10111e8616682ac8e03243438046cd827e1e82241c6cd090517ce7308e470be522166fc8e0e91031d443a283a68d13160c730868883a30d1416583d503a1064669d852c812b02540c8487f9c7e391a43ec34d0e0d116e540870684db116c1364875937e1e644a147bf84c61efa40fcaa90f5e207a438c40d0932011a41ac2630386095a340c9191069178e0db85e2888310ec34084408c57125c31544818e623b2c75b8401090121ae3ee882d03150fde53f87d712320fda2aac54b0a921552414ce0d105121a64df86730fba212a262cebf0a963b4c01e8ee706a21312403c13d100d219e0eb80dc8a5f)) (q (ReplayFast.packedGroup 6 0xb343d08ecb0e7201042c48f1f1d6e1bb476b82a703ba056a0afc14308a20be421c8189010206843b9842102ce3adc3fe86ed09aa0a442c8842d08e63b2c71f8f1f1dae057a0eece530d95073e040835e83970dc43b441bb86560b341004093812608020d0c081037607b20cfc86115562dbc0138a81110603041318aa515463bcc069845102861d3c33c82f910f6072c0428081031a06c402b8ef310f621cc06982f911f22a8c060814310f221dc01381ff08a22a9c552886115562dbc05f81a103fe2aac7798129024223f430c81890b320abc166805b033e0d920d0c76d0332016c0d281a10b320c9c0e38189055e1e841b2841f06da0da42668ab683972aac540888304c62a8c77981430e9e0d741b0809f036e011a0d8caa31de6050c3a781970eda23f4464836511a223ea02bc005004e163c5408ef301a60be45518aa710c22aac43c8b6f10f621dc02d805900ae166419381c70c6e04b40c4843b055e0b3417b87190e7225a44978a14833f02841c040bf954611440ce80570c3204a43b640ad817e0c9c0e38877004e0d340d88aa7138e3bcc0698aa5018219e455181431502114443982f910c22aac43c8b6f10f60a0433d80ad0e9e16a4125823f08b21d34289819f0c720b820cfc883008e001415781718876213a05fc1b1154e271c77980d3154a030433c8aa3028621e443b802703fe114443982f910c22aac43d80bf0fb6142c2d181e30b62016c0cb81a702da05c40b4819f050219ec3aa80ad09b2092c22c874d00ea01dc34381650702193c32288f10ff506c655389c71de6034c55280c1154621e443b802703fe11440d887db0a16168c0f1805b1546050c0cb81a70e9a190434341b190f221dc01381ff064e0d3430d41859542271c289839882bf056c29b878a82b73adc35940c1954e2a844e3887910ee009c0ff8a8115463bcc069845110e60be4552886115562dbc43d8155050219ec2c7874d0a260e6422180ad01820bb431d8aa08183062c3ee81650b3223ac2818905121e1fa402d8129024e249416d86970d2226d44ed866502b622f42b380c112d1056e0ad8969030a0c22060c3ef031d02b655385130e9a163c4e3887910ee07fc5408b6f10f60ec4192892507420cfc455830f02ca10ec35f839f0e82179c460402795463bcc069845110e60be45538aa510c22aac43c887b10ee0554140867b04fe0b9c0c587dd0a1223b45508215138e101402d82db120219642218165004e1a5c0d886910c9e241448789f711f226d44ed8ab903ba1d7a013cef3154a21ec43988611556034c17c867b10f22a9c17387dd10ee062c4768aa1080a016c3be8aa302aa0674228828109b2072c3d5812900c60b6c10a84650a0610ac4e3850904fe2dbc0608aa71542271c10a818b0a121f74779887b05f2281c0e783e3136a095c21689d513b609dc03780ad0152110c0b286910c9e199447c80268183241c4cd815f12ca063c46281d50dea03041fd84bf1192193c3ae4907954e2a844e38215031614243ee8ef302aa0be44da8a1513aa276c0e2825704ee110c0b281b10d22193c33288f903ba1c923afc7250ebd240613b875e91db3bcc5518aa502aa1efa173caa3154e2a9443c887705cd0b862298aa3042a144c3ab82e10d0e04a40d3819888a72a8410a89c711d90b9e77981550f7e1d7c5508277042a271c289863b09c1034e5518aa7154a21e45b788771de62aa43e688fd120205541408453120e1df402d892101a6197c77940d38f7e0a04779815515521f345508215138e144c129875f01a609dc32c84430d2a242c173490d908213da485c0e111e9241e5b78aa9047a2a94551890105023bcc0aa8aa710f221dc3df82530ebe2a840688277138e144c098842a88a73bcc55181550332066c02d89210f5e114a3fec39b072e1da23fcc7fd05b21fe408d490190f221dc0ff8a8115522a9c4ee870c91fb04a4093823c8ee7044425287730f3507ae11081ea8b3712bc31242a79d6e38fc29b8e5f077a3afc76c859b054e14ec101ce550e06080a47dc091040123e61d4839291ef1f6c28284d08e3322e445e86028d673afc35943a38d7e1d343b287190c36213c2f3860b08760fd41d148f58876063c2b3860291e716342cc85e9101123c6050875c91df05541ed86608d673b2c20086b282cb062c3ee84650a12059421d85d886c7014c16d420f8dce0c8a0adcef315462a8410a85930b6e016c066856f0f622aa417c83810fd60dec22881550a06030c32c87a700b610ec0c786011012075410780890f560b6c03183fb0dea23241b1415982b2056c19148ed8c721a7a0f7c08503dd07ae04281ea859f0abc167481f96620c8a0c0c547031a060416d434783460d1a2ccc7db03fe1662363caa913ba207a27cc6c709f123ae2cc856f00b61bac554483f95460ee404181d5031e104c41f48e395460554228828111bd2176555849906720d72340c85d0d01237e0cb819900a623b246dc199005e08a20c9caf50325234602586f506c923363228a2902dd1f963f28aa48e731ce40c448a595462a9422a81270452014c46384090ae60b0a313c66f0c4d09f672685810b0616242a7827d0572152c7758ed70dda1cc444bc87f1cc5220e5158499142921ae5548925082e2b3c179484f8a3a177c2ec80890c9e0d7240dc1b7029e04242cf471784ca) (q (ReplayFast.packedGroup 6 0x2a040928aab049a092c122823f0d521b0435f87dd094a07cc2048aa31036014c1a3845906b600042fc412d8e822a8c2f385e90bda167c22c800105660cdc1e582d505e60c245268177117e25a409683268303206c55241518a261382092c2a701860e940888a4d154a0334068845d049a092c12285a9047e0da424b822103da02240928aa303a2201c314818108b2054418e89dd00d60ac455441518842218454082d712421ebc0a8881d119e04dc012824909e21cb444886d288432aa40cd854705630ac43d04125824a108227ac0e90a3913c62e78aa6874b030c22e823f0b52092c1d244d58b3e2a921d2caa10e9a2a9c1d2879f0112125c0f6811305d9133e35c818b0aa6170a266c7db0a121d0a25fca81088e1d2c393834d1456142427d81ec88bb289c4308a810e950a5e4248aa682130424277427d999a2a8c6198611052d05d66f68df90aea38ac1df8aa91baa2a9c6ef86890d2637d47298e550e06209c472827d1c66074c42641498292138c0ba845c889f0ce42a1435786ae2a9a097c5c10eae157c5a0812e850b0a1422784ce83372a8c0cc8acf033512ae319867f0941128e0e18684893f19bc0f287b5154509660f2866f15460a0412c448b93ba1e920b7c4db0006080a08fc06b023e063207acaa10c8a27040b7821501e9120604387ca88e728a4107446d93a21d62235caa9108213c20a2c145063a0bc20b7c645138205ba229c73d0e6e083a221ca2b144e192419c8aaa878b1b141e2443d93ba207221cceb71c9a160444b8480886f27744d54421859606f21f7c31d09fd0f8e1de88291cbd0f66099894687a7218442143b9849608fc0f843b1954216cc27043a984c6161a1d2c58f0b8100264f180088743032c06381130c3100264938008873f2a8c226869887332a9c40f84f487170c9c2234143828619820f7c4a503dd0dc61e18aa486d3125c0e1846a867f038406a80df09f9091e1238cdf0176082465c8cb715fe33820b0c1e502c10cd655389d3087905960b28aa6865f237c55140f981f22a820dec1bd0da10cae1ec859a864b144455043198e9a240218ac0cb08a50bee05c86c685e702e42cc42f1866a2a8a173c74f154500ae0158aa085c30be42d341df921e077a166c1b911390a7614e8aaa855b217c41642a790c21b82107ca1516de283a105c3d30fe500e617d80388407080c7294207818a032c52683ea83d7008400e84a083c72a8c09f869a83bb183443341cf93aa16ea0e5c5db04ee122a0ddc9dd0e1906c65158a2910261b620d2c9dd116106862a6820a833f02242a9885c8303125c314826311a9057e51485a4820b1f3c55340d383ae136a060ca210f7902fe149822900ee017c22c40ad89a2251a035c19911b601aa052caa905e62b3c18c409d84ee1d3412a408391ae245404e40578f0e1bda013c1130c7a07ca009c02700262dbc0698873018221ec4308aab154a2a9c43c887703fe015c0418327038e1aa45408ef305f22a8c4df8a290e2218f450a80930252016c551814308a225244a1816f026e1b9c05282f9073a12ac1c5831507c60ab2052c58f0e9210ec1408809033215640d3818f0a1e22ac3fa84f681270f3c2e3408380b6166202bc02700261aa47798aa30182050c43c887703fe2a04069845110e60be45538861155621ec3ce850d0cf6020c77981ff15021aa43a4879d0b1e0be40ce87db0a12166447985050bd215642ec8325019e015c51485ca810711b419340578082171a009caa515460a04013858f0c2237546668aa3018218c412380ad1972082466a88531a2a1af468e8aa50de212e438d800b0ad615c4779814310f221dc0ff80d308a221cc17c8aa71cd221847158aab16de21ec02b81c50d7e0d343ee85990ade016c3d58ded032e0b940948df90aea0efc009849f094626fc387815b0ed20e943f580830f62075447b89688027016c0ce81ff1502098c5518ef3028611440cb84d90e9e0f0c3188ccd1972082466a88530de2341c33c82f91c562aac023801f108a06c40418e0f073a0eac4138c3309ba311c71f8ddf08f6392c35285811c66004a02bc8611c5637546668aa3018218c412380ad1972082466a88531a2a1af468e8aa50de212e438d800b0ad615c44398ef31a0e2aac0cf839d09ba377c6fd8575077e06544138c33072e193c1cd8b6f004e2a04441887910ee07fc13180d308a2050c3a78611078619e45538e6910f602944308aab033e0e5c1cd8b6f004e2a0444180c104c62a945518ef301a611440a1874f015a0be408981eb0302068402b81970eda069447e88d509aa1da400a836d05e2028c04940a5817e029402d80590b32311c193861908f6071c09486a5033238cc7268581002606dc02340a59de607fc05f8aa7137e2aac5408883154611440a1874f0cf20be40cb876d09b204a447e87c50c321f7428484bf09be1b9c052832b037608040c48091039d0296555818d008e0214103835f09aa072a040c45105f22aac0528aab081a127c1118421008e07cc04088c906da04140c4875d0376193c25f40a58ffa077417c8aab0ed21ff41d283b9014a0cbc0af41dd886e1d6a0afc20f0eb9056e17c8aa3154e0ea43f587e90f621b7c41f40138c62341c1e1839d186611ec779884510aa004c29a85311bda2774386401385f214e47318731056e057c00982af05ee) (ReplayFast.packedGroup 6 0x21e4009820f124a2aa404184011d963c7c6238e2b1d6e042c1858aa7137e09f414680d701be0c34410888d0fb90a36619828b0aba084468785291552037471f8ded0176344c35e85690ad605bc6ea828c86cb0bb455343539542270428383b0861b0c744ea82010182016c1b1430b91a20c3418582da865f37b455484011d962a0478f8c330516157405d8d13188e084435e8d0f1cd2044c71585690ad63adc1c9864f154e37544df82ed046a042c18f8447041e004c43c81ff065e1f6c3ee83a10c9609f4451816f0a5238fc146432f9436077c4df8a810106203c4da87eb13aa016c06085b70bc20c9c1d087210ec6192c4558ab9122a23d218fca810d7e1b041a687dd10420bcc18e852286272a9c1f3426f80ce06320fccaa91bda03742bc41cf955237b406e888482ff183c48a8600820f1e9c0c7843b020e06820bcc05b063a08a2087c94b168e251a022c0450d5104363eb89bf1359011606880cf008a0f945148a4d1015011602289bf154d041e45e88b90c0101e64908563103901162d48041008a030c54080790e922a9c23188090aa2156402589ad09961f7430f87110c7a254c11a8947031e1fc4455404b819a093412285a90e5e07fc4348001063a1164025805f167a08a402d85fe817f15b430040798c16182403c8a288107294c3b589db04dd01e62e58aa68097033412682450b521804302892500b602fa022c041049a09142d482fd00f2109c02287bb10960c740668459038e017c041873314e629f44ea804b154d020e21382fd135a19d419382fd154e1e4c0ff856d0bd5011603c82fd0082093412285a9047e109c06180cd08b2017c022873314e629f45538849063a2754025404580be01740e3842705fa20540bc804505fa19d432889ac808b2a9c17e8749137e21240e78517135a0c744ed872f0452016c041856d0aa217ec30283210cb62454304860b121e0112041c18b0f2621da025c22900b6020c59e86050c12012a041c5ff021e012e30586671462172a022cab914621692020c0cf008a03440208a81065e21e443b81ff009627742658aa6809708fc2d482450496011406880c3019a0cbc4308aab008221dc43c81ff15020f541268aa709960c744ed89d500960df4327837b017e016c1798327069a083c0838a810e92187c2df879d0cd2063c3b18083063d041e0838089021a2cf406088090e421812086c0c106c5012e02283ed008a03440208a81047e16a412280c306260cbc43b887903fe093455384cb063a2aa44308aab10f607e41a981c708b2073403a827f07261c544928aa315562a04252804b06ca0e8c550810d02ee06341b6876902fd0d4e02280d100822a0411f824506260cbc43b887903fe093455384cb063a2a8c5548861155621ec19387dd05e6189c02d87ab1542043416d805f08b2073403a807704fe1c5410083530ed10d8e40487210bfd0d4e24e88d0865f01041ea8aa71502111c39b86bf0d821f74407431387ce2a9a173c0a1014909b6683826d078611ec349868b0bed04365508a81021a10741738aa485d719bc3b2402980f200a40c4412d93aa25ba022c045154d04462cf8aa4808b01140968aa9019e0734126824b02222a8a16bc90905d504b636b824b008a033c16b8aa1154604b216bc30108c50ac62ac8808824b2744322869e814f07f400a819b014e01aa022c04515522a9c1188125069a2a94000845910362a8a118c6750add0496551823f0b52092c0928aab154e0ac4022824d022211640008a81155207fc11842b1870e0604044810684631f344df89dd1369060643c85c2822304b40284045824a2aac0228111049a092c2d4823f01862a9c0838089010a2024393874d154208c4158864f06a6177428b85b903021e842a38aa2830311640c08aa28563011411f85a904960934092811101862a9c555810701122024393874d154208c404282450562011411f85a90496049408880c3154e2aac083808910121d345508aa5100e2a8a158c45905661e842d083e707260c4c158423195020494555887b0672111a083c4a50f360fe40f64045954e011455187490d5204445408125155609342d4823f01a2030c40480890aa215640838aa3049a092c028812c820f0af4526845905ae000415987a105aa1dfc32781ff06be213c26b88ab0a2e142455085b90316171c2a3861f135a0dd40c787ef04610146176811309a9011655187490d5204445408125049616a455389c71542030c4048089065e1d2455385a90222092c0928aab018620242a8808901a2093411f87bb1546271c0868aa10d522a0412285170a1205e42768113020e068c15e8a4d08b21dfc00082b30f420d7c0c5818d00a2011441587c4865f1764327812d05af034455582bd149a11643bf847480cf019c030819a822304444df8aa683ef003c3c041d1879611620bbcaa303460d8a096c807154904460bb80d1025a2a040928aab049a092c122823f03a2116415e82b30f422a8c2e389b1063a0ac455584a5022202142ea81f685632a8c2a3832f154907465528807154505de096824b0cea19cc5518177070e062c0008459100e2a920bbcaa30ce61cdc33a812d024a2aac125823f0f36022412585a9154a0c9c2e188070bdd04b65538aa1154a1d343378a81024a2aac126824b0b520bb40c28513022610ec002812d0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x12e2e48923009502b65528aab044a02b45558a26815b000c04887d3154d025e5528037007606340018aab019e03442b083e50082025c1128091144e1f4c553409794a6296c0c68003019a033c0618aa3049a092c12285a90432085c094805f0ae61164014807700921f0c268855b033e012a046c08d011502464bb897909a210ec2b3833e809725dc4bc843b02fe22044048aa6809327745548053035d00ee122804b00760124259404b808a005c5558041049608fc552840900962a9a03ec48b0491012e0f881f51456223a01bc045049608fc24c8037002e007c0238aa4806f033c0688561149a09341228037000a1c3c052818c806f011424c80c3019a033c068856107ca0104126824b048a16a411f8037015a012c17e802906fa071c02e805f154e07b40bc808900fa2a9c4df8a4d067225e404889bf0a122a041938793017d024614680910dce251c09989690f5a02fc54040918eba0dbc5408349017d01f621d84410e422022025caa7015a277418e80370672011424c80c303c201044df80c3019a02b44ed89dd063a00dc022824b093216a411f8979154a012c373809700fa22d42f28947022607b4044830c809706140208979015a277418e803700961f4c513404b819e03442b080450496293419c8499048a08fc00a804b03e61ec4048822312d21d74094837b07360e5c09d864c83c310ec0f08201137e033406780d113ba0f9412682450b521ca4390874d0e56110455083ff135a05e43ed805f10fa116403b804a814b04a4052428d8ef22a9a100c43b0186011412585a9047e202442780890b9a143c0f6818f0b5600520f0c0cd049616a411f8075119222d422c805b00ba1f641b1413b895a0782056c0cf01a21584526833909320f94020813b12f21f0c4b781330f621ebc0568aa7137e06144a3844b0dce012a09dc43b154e030c0228041049616a411f813b101202240f68113002a226c43a413b8e521cac26540ad85fa0a5a01bc0cf01a21584022824b149a0f9406680c31546093412285a9047e0634001813b08b200a403b8037025208f45548053035e067c0d1896c806f08fc2d48245049609340228aa30186033406780d10ac20f94526813b08b201dc0148003015a067c0d180c912de22243d7818f1552066c2e4803710d506be18e82db07f608020d1c04509320334061824b0b5208fc26881350112156c00a81ec833f1cbc39984cb154d04ee0018499038e017402f81ed011203244bc84d1087604d43908809154d04d62b38979087617240bf89231102202455340c9815a000c4b787af0f5a2aa40cd81a3035e2a843a689c10cde14644d881350a0e1cec3998107031502b618e88da814b1e9c4bb896f063a236a025caa7150201044df8aab008a092c06780d10ac2293411f8015093207b404486f307ca2aa406680c3049a09142d4828d063a05dc052818d01921eb41ff878f000a012c21d897907b225a2052c23f002a01141258aab09321bcc06180cd01a2033c1f28561010601044df8aa3149a07b40448aa9049a09142d48177065e063402d800505e602fc05689d5098225cc43487c30e5e1ca40cf80a4815b2aa4056805b0e421c9c3a885e108820ff409d86370266062c4b4856d0b8622e4463413b92920302056c809015a1f1c21d813b12960302146c4cb109221a439787370e522024056860b0c1213444b787c30266041a0cfc133015902fe4d6873703fe060200acaab0082093412285a90226017406880cf019a116415e802900ea01dc05f849907ca0a3400a87290e421d343a8872b1542020c0858aa7137e132c260831d065e016c2f083fd0cce252450d4015954e0114551831300ba2aac06882bd019e00a422c807500ee02fc1f285a904960a34554827f0002044c122823f05da042c173873703fe2a940c08aa90112067c00a837b06150b9e0228aa30186017455580d1057a033c014845900ea01dc05f83e50b520a341738001150226fc3a089ad0fb60d32197c29304020b6c1bd88d0861712b422b81e0814b10ec220884f101203a41d7401595522aac24c885d03e20d7c1bd839b002a029419880a1008d0b9e5548aab0932044c020824d049609142d4823f0e5e1ccc0338aa5154e26fc17684cb135a0c740bb8047015a022442e835f06f60b9a056c8090f8e182c30480ac851b118c55340bf81860c4c066805d08b2000455180450082093412585a9047e0a341ed8c471cd20c2c5408921154e26fc3e685650b7a11c44f0872f08a607fc06080be86172a9c54081130c220bb41858a2b08a6083c419880e8617042c3188aa908aa3bcc5408f1f1a0e30cc145855d0176344c10886bd1c562aac2b4856b154a34741e1869b05e21bc4666827d02d2080c02384b90a5632e400f82a10a5a11ec0fc87530d160efc0e78e3f0be50a3654080cd149a0a34245823d087a04dc124872f03762a9a146ca8100ba0c4c22c807700ea000406780291556034415e80cd0226030c55180451a0e010412682450b522aa4197837b051a1cb439b87270d7e1b041a6813906a6042c55389bf0fba1414179880f0d62016c1ad8a2b11a20e02146c3130b520914125824d008201146838aa30186033402e8aab01a20af4067802908b2000403a8077065e0dec5268a811cd2044c11f888306ce0d945268aab1502220c1ae8089088e) (ReplayFast.packedGroup 6 0x66c01b805f00621154114831111b619540eb8015049608fc030806309de0af422c82d3059e0ad451487fa80f32a0439b86730cea0faa032c4af0ddd018e0b38661154e1f34540880e80c32aac0208a270c462a9a02fcaa1138219bc3a6876080632a9c0188185019e017c55481d7002a0104126824b048a08fc03089bf01be035c0af40618c6a11640e6800115021e0c0bb8aa300ba049c3d582f280bf00c455380cd019e061402089bf15462aa40eb80df01ae0054126824b048a16a411f8a8102be012422c81cd00be29345408aa312f2075c339867500ba03240a288e080bf203c4d887db063a05dc02e4049824216b2018caa700822aa400a824d0496091411f80d1019e00c4024818502ee2a8c17c842d137e075c0f182e502ce2a0402d8103031200041798a4d069a0f4c0fb8aab05ee0b3c37387fb14521792018caa9009206140bb8aa305f226fc0eb80e301be035c5408a4d02be0b34449800100ba0bcc3ed850900b600c414682db15560af40ad8081155101760008a4d069a21f40fb8aab1106011c15787a08093114455140458c9613aa01bc1a70d1a2a82018c05b02521baa014c4011d963adc71f81748013293449087af001217242b1807912d227640948667003305e42f04015819a00645408f1f008a341c2b480c318660a2c2ae80bb1a2615ac0208eb7049616a411f8c4704221af40148e69006e00c43a68141102a017c5528d1d07b600541e186f11d9612e4200808313ba2754150827d0a5638fc2968753154e01843a5801302e900ee49085f4806301146838569018630cc145855d0176344c2b58c470c22084435e82a90f5212e41508aa3154218c465c8037005200ec734801915023c7c126824b0b5208fc5538dd5137e0174484871b155638ac03187370e4e012440789b5154a3474212803107b613743fd82031d96377c00f8083037627546fd819503f233342bd8e3f00c9018e01d8aa7120a017400c81df006e2a04061824b0b5208fc1078a1b0f2202240c08083040e20844ea806280cb09b4009874b00c31e440608089101100de01d80c30032092c2d4823f00c200dc00a8065154d01de623827c80cb2a0404189bf03be24143ea87db069a083c1c58a1b0f2219cc04484c100c7030455c87451011018601d80291cd2011468380c318660a2c2ae80bb1a26311c10886bd1a1e00645408f1f0ad215ac0208eb7049608fc1ed899f1d9610042188a4d155638ac00a8aa71baa1fb43e687d50fb6380c6f6834d1106111c1c58e3f03e6004c5528889043e05bc68e827d11b100ee5538019150200ec515820f154a1b0435f872708a6030c022824b048a16a411f89bf00ba22ac3ee805f135a26d455583db15aa07d4526808313aa1d2c112832711d61424094811b09f2134428088ad12d100ee00c8a8100761cdc3398675071500ee125823f008a2a9c02e81ed011226fc01d80191502030c12685a9009226d40e58a4d01062754060820f142e1c9c35f83270a120c8202fc019150210c202ec041137e044c18180148093107c408403b954e030c2d4824b047e01140208019150200ec218801503da02240ee81f30de638ac04180291cd2341c619828b0aba02ec6898c4704221af478f85690ad61f340ef87d50fb612fc6f6834d0026083c5528a1b0786087c13e85850f5212e46ea82a10e3607e40e783bf104e10e4719884d1bea377c296852b1a3900ee00c8a8101860114126824b048a16a411f83db006e00540f6840b080e020c04481dd154e26fc0ef87d50fb608a41a6838b00b6083c3398a1b09822ae4333891506c500de5408861144e0e0a014c3e7154d00665518045049a092c122823f01a2033c1f28019003a0084024849900be01141258049093208fc00c8021003601843a68049047e093402080451546006401b80cf01a203341f280c3049609142d48029007625dc0d184d10ed61d8c02e85aa80c300540f984091549017e550810b0a8e2a9c0f9846300ca066c554405d920602fa024c23f049a01040228aa30032033c06880cd07ca030c12582450b522aac014803b012208bc02e823f0b52092c1268041008a2a8c06180cf01a200645558245019a0f94014803b012208bc00e8061009101760f98467080500ee01b80210036112c089803b08ce100a01dc1f308122a9201bc7bb13821092014c1d701b2182c014872f0e4203e455284030216087c23381f28053110402d80e900c61e2428e831d084a1ca439587bb1361006606185a9006e2aac00c80290c1600ec390851d0a1e2a9a01dc5a901860334002804b0c16035c22080e90a3a1cac38340298186033401b8aab0032001401d818f0ab6159c21d85a900522a9c40487210ea21cac0bf8083110d00a60208029154d012e30580d70e5a1c9c27a844080930334067824b048a086c10c809908ce026c04683b880772aac0208979154e00a63e98a26803300dc01d818d00062aac06780d10ac203341f280c315460104126824b048a16a404b80ad00be08fc2d482450496093402080451546030c06880cf019a00dc01d818d012e02b4001856107ca119c0f983b900ba022404584590052023c03b80190132086c0948049033e25b426885670095017e10c82170252017c2b98459005201dc024819f12da13442ad804a814b029438740bf91020e9c2d581870e01)) (q (ReplayFast.packedGroup 6 0x21e40ff875310e639a44308e2b0026100476587410052103455381bb114637b42bb8df9077e1a4c2be88270b06392c2c48e610e621bb476b8eeb0a9600f414a83ad0a923b9c7698ebf077a39747238e33109a37d46ea8dde805321dc43c8aa10052044c31d81ed064e02244798aa680530bb45534027955206ec55340199e3e00640dd8aa68033375438d8019019a311c061827c803314ac29680288013092c00a8aa3154a0934004804900a22a9a004c03100820334025808d049600540408aa5001201e455480c318660a2c2ae82110176345435e8d1d0de212e41e18d070b522a0403280770a5614b43a98a4d14320244005856b0542020c0678aa3049a091411f845900020734013872f03fe041c00c402780f22aa45268a190106009c390874d154200643d887a705aa063c22082af0b9204e402d887110d60a4c20e8032804f1d043b18063149a28645108a1b07a638ac71f84db08023b2c75b8aa91bda37e42ba8693077e209c2be8e4b1cc20a6c2c48027017206840c0818f011202943e5805c804f018c37784ad1c7e1264526808309b6026401380011c56020c2008ecb1d6e1b9c1578aa71baa0f9c2c28ddf1cd237d4398884d0dda38cc76b8e471dd639741de8ebf1da63b9c247803d052a0eb42a48ef308a201c42898aa105e221c2038caa7137e12640418071133e22340ea86090236238c3278347011d01c655389bf00e22082013c2d50f420ca41fa875d06be0e6c1cb8089010a2a9c0538809137e009c11a843a813300040c5809901361b9c55389bf0fba01c44da409790ee21e40e3859f0dc60124193811306a500665268329003225dc268812b026900664b7896913aa04a4060801880f32934490843d0f5e0092038c4df13aa1992032c0150496020404680090dde12645528091149a2a0406680c3154600c4020824d048a16a411f872d0e6e1c9c36086bf13fe01f4554809708b20b845268083000202c404c8071109e0b5421d860d0c1e0ca44bb88dd02d60192038c001056a044c55388d5137e1f74179817913690026048824b002a29340668a810106030c5518aa50062093412285a9142e01e42238a2b1436288439687270d821afc0048aa905c2025c22c8001069a026404d86e700e22a9c4df87dd05e626b4191831f00b60e0409c84128137213c16a8609047604b433340998a122a9a04bc04900a22a9a048c08d049600540688aa3154a093415e804900a22a9a040c7490062012c06180410b5228a404080e10b962a9a040c18f08761564279404b800603640668aa3154a00c400a824d049609142d4823f1502012c39687370e4e1aa412484411552016c077851b05c2134c024805d08b1012e0668a81149a16a40208aa50186012c619828b0aba084405d8d150d7a002c2b58d1d00ee139425c82a101322a040468a4d053e16a41258015154a030c00180cf01a22a8c11f80970122022404d809701220224540800301b20334061808d15462a940188015049a092c2d4823f10f221dc0ff8aa7115606ec334872101022aa43e5844108b20b8428d805c81371b4c36d8a2b0f221f2c24483b90226011c0fe8aa7150222ac17687290b5e06ec03182af0f422aa204ccf1f00f20fdc22384731cd2004c68383c30a5614b43a98aa7037600a2033c06703e5025e54085a9011a030c066804b1546026443c8877019203545518041011a16a406180cd00962a0404c89fd10f221dc04b874901ea07fc439864f149a0a7c126824505c209fc38a809b0922066c0948711064e02fc553409b808221e443b808d13fa1d2430580c30b5202b406185a901d2146c4278327038e18f404d40ad954e1d244df850f05e602b444a40c99552069455340bf8fb61412056c6e7109d026e15a8458812f293414f800301b203340618aa500620054126824b0b5208fc44180968133293414f800301b203340618aa500620054126824b0b5208fc36986db1456025e04b87210e9a0204124844115421164554851b081a0bd402e40978c9e182c001808f0a1e2a9a047c5df109e02243e58361013e011a025c0d90096116a046caab011a2424553408d811a2aac59c808e811b0234048c0d9006216a406180cd01e61c8430587230881023e555808d154e033406180d9006216a44df88ab0a1e1e64390844101e2138a046caab00620b24020808d1556289c55589770fa62a9a046c18f154e2aac2ad879912121124513408b8e920ac2040c6e30221019635d894a806f00dc551406182a22a82022c2f3154d00c60188aa4806f11541144031806202040188015049a092c122804509de00dc39a8aa0808b16a412580150062034403080cf15460934122823f08b2011454086a9145211cc29286c303d2129a022c0650ce61afc022406583ae019401b8aa101162a8c1cf830102ce050a045c463154d02064bc89dd1039017e1e981f715560b3c4418046806f2a04551849b073e00dc0b4805e80cb000454080650e6e19d40ff84cf064e060455583d10fb101965408aa300c601942268783154d019600084ef1546049c46d8065155621845138a4d05f602c2032c2bd059e1fea031c2fd05fe05ea030c24b002a00c4551812703ae0934122823f0caa11540cd88db045200dc188805f00c2293403280790102018c32184ef0ff60af4167845881032a8c1268245024e) (ReplayFast.packedGroup 6 0x3d2a008c011017905460b48aaa81e7054455540e781ce03ca064c3cd0191039e07280e6808b0114550414393ba19f20a0c4350602050a081c103030e150455240bf817e214a081c141154219bc0cf8103154d067e153818715560a645508141155219bc4ee846f0f6e2aa201fcaa71baa00fa0a2c46b0c25050632b8aa4821b035403b40fd81fa139a01bc59d0cde00da01fcddf007d042602d82e481e318cc38280f082072a1408640298b1e037c01440e38206050408440dd9a66022c69840218042007c06e40d581aa035c0a240e181c2038c0a2401b802e006c06e41878d52061a078c6e9094103a607880e909c506562548488832723fc03e4067954e2a940338174830f2a04239402981c200a20bfc05b0252121209bc7af13ba25bc09b823c82f70a04002825a81270be4049417985f209d20bbc6e70731042e6ef810a82eb2a8432282ec81430be4050417380820e22085c0fb0215025e06b80df01c6025a0b7c0051a8d056e3e4815a82d72a9468e83c30a5d05a604386ce825704ac555416786b2155204cc0990f1e2a9a04cc0990fbe2aa20afc82f11ca074a0adc78f0a7d054648486a2828b1e1455340dd81ba1bf2083c8a70282041a05ec0bd0cd9042e42c810b028311846fa413b955621bc208413985f211443aa41358aa60c82017caa302aa1a6c017877c81430bf405040e581ca2094666806a82670334144824e825b1e543fb412b873a1512093cc470c22131a08fc62d0d0603ba08dc13f0f7d04464e8861c821f05ac0b9832281a7034c4128ccd10d902fe05f81d88217384441341099c222142083ce110af5040e707885081f71d4c6fd40718e3601c207cc2471a25002e123800a817702ec68940f58176002a079c4bd0a5103be25e852a81cf12f468840e58516132206cc28b0ab9034e07384c881970b5c5534027944e009a064c1b9021103161e481bc8133031404c4085810a2a9a063c7d5055903060638314815b1f8c05640bf81ce157205cca81093502b6290840480932a9468e83c30091029e0a785b4814b242428482688147130c553409195422a9c04881850096063a050c627154d026e23e847f1dd1019e09f87bf000a1b3202ccaa308aa049c033828f00b2064a04cc0cb064e145204bca2902be063c5ad87128123144c08d408f8bca1112033caa300b21154033408d8cd2057a045c225154902164df878f07d1020e3ea879281031b143da407d8c9e17c203ccaa100c2232c26b407781a6080a038c5750aee11846fc406b851612c2033caa3024e1b52032c79512ee043a02fc3c907ad01765268861143101460db826504a9012e55385130e8d00de55387d715422a9c4e38036809334a469f4045938e03ea01fcaa91bd612d442d4037954e23fc2898801064a1b92019c1ff0fba203a018c705095500ae5408814805310ec04540279456204c1ae401993820e4200aca270fa5002618e8451072100165528009002a092c54080050e6e19cc33a8327149a00aa002c01915522a0417080091546115406180cd154a049c0188015049a092c12285a9047e236c01b805b0066009c55484551502001416888b50876110420b8a4d154e1cb439080a301420f4c0158809082a21ec044846906bd009e01380290d7e1aa42048a4d007e21dc0228326807f285c38e8a2b1556019c0234033848a09345528aa30012049c00c8aa9006e115446d8a8105c203340188015049616a411f80330e5a00a452683d300562aac43d82cf012e1162019c05b118e11042b980050fc900a622a8aa5024e236c0138473041e28ac3f284090e1609bc0f94027954a049c46d86c3118600fc08f4019819a2a040048aa3154a00c4126824b048a16a449080270e5a1cdc36086bf0492106c00287a3005215cc1618aa50442049c00c88a507de01aa014c0190681009e5408aa5001200541258033004e001406680cf01a201045408aa5154600240938015049a092c12285a9047e21e443b8b6f03fe00a4024876b0096236c18e870d154d012e0258573000a2484552812700a20c744eb81790d36180c2a380c1007e1b0c10740518e1a2a9a025caa1138210ac24d88cd038e18ec180839f08b2089c0d5805e8093033449085a9048a092c1268aa30012009c00280290ae621dc43c81ff01c2036454080310e820d2c0724033949a00ae5068443143100a643b887903fe2a0455281270586088420480290eca2a842a3806b05ba10740154027819a2a045528aa30012049c0188015049a092c122824908761cbc3b1876b004e248454081270ae617f402d81790a3e006417289b1031e20644de89b706aa0c22013c2c3004e218443d8aab0442025c22c8063059e00a6035831d089a067a013caa5024e230c1098a5b14190066093805b02f20b944d54009811a01045518d1d154a00c475b824b0b5208fc06180cd18660a2c2ae80bb0016084468a856b0d7a012c54080811a0e1bc41e184b905420024430887310f221dc0098e6903fe006443b887903fe009c619828b0c22311c10886f10786341c50580770a5614b43a98e3f093221cc73488611c56004c52684db08023b2c01487210e9a01f45508cb91bda18c46fc85750d260efc413857d1c96160c73085890e621bb476b8eeb0a9600f414a83ad0a923b9c7698ebf077a39747238e330d16333423d402990ee))) (q (q (ReplayFast.packedGroup 6 0x2a9c550800b154a0f9c0188c4703ba377c65b81e71cd238fc1e18ef301b2341c07a80bb0d7a15c442b8071001e3adc7658041080237b43f08aa3039634740e3811f01c61ffc0b485830b12333401b8e35008e006c2c5858d0a6e38ac4698270808f3754619861103ba377c06c8d07017632dc35e88570fc2038c2008eb7154e2a844e885131c6a006c29b8e2b1212289c350869d11d201da01bccb7154237545538831105e07ac31988a2806300c4196400b8c22375461980d91a0e03d405d8cb70d7a15c46a3885700e2003c75b8aa1154e00dc62381dd1bbe03ec08380471cd2002c554803f0376038c7158e33154a0f0c1958ecb080238fc52689210f5e05a42c185891a3a03bc3ff80a30a6e006c00987cd13ba04dc012843c8017011c7348dd51866351c3088037188e07746ef8339001e3adc65b8aa1154e341c17c827f154611440aa827b154a0f0c19582850c2a1aac18c828102ba3b2c71f8593019e099c52683e503c204e43128e2b09521c941998709015234740e38e331c8e33340cb8099045a014c094811d0a6e08f410180cb0f1637b4760800a8133095c0cd80a90e4901de3088c330a6e0a1c71580d50d420f72023c3e7154d00de32f8aa28063033404a814f1545008629b801b9c8e061c15580bc801f2a94550800f15462a9c0238aa1001e2a9c00d802b05da2a043ea87db127a18ec1a685d080372a9c55089d11546144c04c8aa71542003c01b89d115462a9402f8041149a3b2c6a383e71cd238fc6ea8c3301b2341c07a80bb196e1af42b883c3188e184407388af00e204f46ef80fb03963bcc666806b0802144c68e81c7023e038c3ff81690172008400d80d501c201dc018861703561cc471a82b71c8e162408185371c5621843cc8a27003a165400b81d2817334746f68ecb1c7e18442008cb7154237545538c33105e38d472381870e620adc2c480b9020638ac14388610f32289c2ca81bc817337546f6883702050266555813b10c21e644848a27003a16540a08098808f2aa405c805f008302b409a403795422a8c55383ab008200dc1768a810c7607d402340998c7607ca020caa7154227440f7813302e60a2406681e514fe07c404e893f00c1003e5518497154e2a844e88513079e2a9418c8099154a2a9c5518aa1079e114417c800f000e2aac19c844f04f212b41f3827f00821d543e8825d0c8d003e17c8aa106320f3c00786150d5604e414282790b26097432383e7149a078413f8aaa81332aa404c81bb15560ce4227832b14b61ebc0c085b1069a06e409881da83032a8418c81810c2a277415985930f4a0eec0b841f5867204ea00fc433003d07ce088814909d104ee5538aab0dfe1e644848a2702761f72081cecb01961e2c7608865020507c655382ef00fa17120f7c343068a1b1409941e3938e050a0e3caa5078634746838c33188e079c07784870209017e24b800f00bd020622c8080820b341c4268105004203840f1415d8502057209ac9210f9a10f44ee81350f5e29340e38137064e00920a0c66b03ca085423285530ada108c5528321038a218a09ac9c7028619ac0dc8001154a11640db849e82331b0443c8a0c81932a04310813508e103161e380c9018a0d140a040258232009416c851f107107a6305851f1219064618e8304827b32dc619861101ce06440778d1c819304f4064403795421d3401b41e3806205aa0eecd07196e039c0ee41e190c22a84484877b018e144c40681e083bb1f041b8400f88f2206c00741bd8c661c14445400f801e0d1422c83c4821b006c08641818416116430a417383ba197209ac58f0cea07fc1a6818081232a843a6858f154e22ac04840dd938e19bc31383f30fb60d341758005027e098c3b840cb9baa2a9c6f68aa91a0e14ec7298e550e060dbc47284a103a603741064047814205ca00fc39b0f65007655387d50195005e4848aa1138e144c00f801d002e129402381bd04ee04d410a41bd803e007400b84a5037a011c08986f683c30c8444585530cb102f64018eeb0f16131201ec0bd067a00f20eec0cd02a6053c33b82cb05dd03d605d80f483ab37546ef81d483b30be406683ab0719075608286110905073e6198d07105e008400d8233039d06ae6198c470355049e619806b024e178c65b41cf8c2208b2093cc33024d072e34781068303154c0c0415d82ba034412941bd844207ba0ddcaa70f3227441ab41ab8c2208b20d1cec1034210040d181aa834f1b2c4328401035d059e75f81a102ce069c0d2c4011dd5059e200819e828b02f4773803c82070cf40b340f98e620adc0d1886501f23bac0d2829481fb2aa44908144807b123c01e829480a3040c0618051154a0a04293409b90f221dc3ee85f880a3040c0618afb00a22a92005c09b001503de37c8aa080bb28b4356805c81a703dc07e40bf81a61a0c05f41b9924218bc1bf41af8b2e06aa0d3c0f9034d06a67298e5504060dcc1b581a8835703e477581a7852a06962a5803c83470a8c2c841a185463b620cfc6ed0b21061e7268e6282d3392c2bf40f581ea15aa07ccf1f0a9d02f678f8556807b3c7c15c400b88ee03e41048cd500d6209468784b710ae1f8442c8e4b1cc21cc43768ed71a4a1f046ef8df5109a38cc7238e5d077a3afc7698eed091e0eb4005856b0ae201c41df857d0b06165c01e82a506a2) (ReplayFast.packedGroup 6 0xc842ec88ab10f200c2005ce471d6e002c00f882f021a1b2a02fc12303a101266f68aa91baa2a9c0d380491ca63954381815f006501760668283029e025202ccaa7154227442898aab027624244308a270f32165431d866b0222052411340538fb6101201eceeb1d8200f2025caa502362a8a00ac799144e21844848029137e00541818817114203fc214401f8042007a024c865035d010620080f880772a8c5538aa5070e00a408d8078805321dc041401f8e62059a005ceb71c6a0084723873102ce1b2c3c680328003002c0008a808017007c5528001140227e40058aa700522a9408d8aa280532a843ab85130c7e271c4008067069e0e14551899900be25b200fc00100762a9c005801f134e016200fc03b154a00040058aa70052281c025801f009100a60148040803f0ce400f82f914fe09fa025caab0f320a72024caa915461aac040827700c21f3402e402980762a940008aa70016012453f802915450106005803b154a2a8c355808100a500ee553806b1542271c03781e5010a2a8c035806f03ca2a9c005800100962804503804102a6053c555849505762a9c55089c70a261d5c06083870fba00ec0c9859308b20acc0328170810b050c554403b954e2a844e38757064a00ea037caa300022a9c0358aa100162a940978aab0672012c24a80c1070e1f744e385130eae280450387b50b260344067806507aa10ec404884f0ab20acc0bb818f113e239c069404b870e012a035caa502362a8a033caa10ede27441c24065821e0564194404b954211b43c7807880772a9c2898757009601aa000c00b00022a8c0334001954e0004554800b15462a9401d8065012e017c0248339081e296c09b406580ca2a8a01dcaa515460004554800b154e00ec355861504ee164c03087cd00b901b655080df01ae09044e8834e80cb1f341408077086e271c0ab88351541018641d82d908760ac202ecaa90f5e2774160405384ee2aa455387cd137e2774032843b1012156407e403b95462a940008aa715521f341408077086e1abc0ab859304ae09dc3fc803a80932aac2af80528003012400582a7000101265538001001601240978aa0809300040058aa50abe2a9c063805d1546163405286a680832a9c005812f1541007e0a6825f029a0a1417c8339081e0f3c21784a9156e09ac00f4029829a097c14283390c2a033c06883e500da0102000caa707ce012417c8aab067209fc0248aa515460204555833900162a9c1c3800114520a1403089bf005200140c9808c80c3185435580cf01a20f9409c806d0e7e2a84030805880db12340ca40019546114419c800b154e103c1e78093095a12a455080c10fba0a040aa81390c8e0064355806d00de016c0cd84050242062c000889e80332a9c00c80908103164c2c7861480f32a8410a805880ef1f343dc406b831e1564190404980162a9c024806b00162a9c1c3807700922a9408d8aa280ef2a84060809b01060852035c0591546046c552406181ee1e3c10a4059824a2a82024caa300162a9c552828102ea001409f83a8808b19d43ed89ac806714e41f1402190fe061a00ece3f02d1002e01980491552011400e8aa3154a002c5558aa7137e1f344848a27019203140104049808a0074552800b006601645558861154e24243cc8a27060e08740298089137e01243ea87db0162098c45988b70c56179415f843b01d217f2024caab10c22a9c4848799144e014c04489bf011e098c31540339546002c00e8aa5095e18941ef83e1112500865538aab0f322184047401d808a2a9c5408049008a2a040058aa71546007400584931545007600e89dd02b61c34118867303710076552807707863474683801d1a4a1f0455383e71cd2184462386311c7e29345408dd50042015c55240219de603746668cb9035600840198e2a80932aac48480c7099a21f2010c4011d9637546ef8c3301b2341c05d804910ae03ec6f6806101c638d4723818701ea15c4038810702d21cc415b85891a3a008429b81031d6d00862008ecb1baa30cc06c8d0701ea02ec024857110ae01c41df81690b06162468e806b00c205ac71981cf0041015e131805680670f4c06386bf0d8200ca03bc16f0d9901866838c3303a9015e00287d080a72aac43080f2808b002c022813f154501160058aa50f7e2a8a020c2f904fe10640bc401d8c22311c6198d0f017e2a8a00cc0050325003e5538aa10a26274400e89090bae201455389090f322a844e885130bae01842a9863b1175002e0078aa71542144c005874d00a6002c0078aa1154e015c2c78aa1154e0bb431d874d0cde01140ef8a81030a0ce44e8851300322a0455080a1154e061419c89d11546163c3a68aa70a2600140aa8193062e17644558040803300641ff803303061b0417580050ec6064c19085d9115601e418781010c1e0c6a02bc6d71551014e55586ff12120e5446987dc808329345538513087600c44fe812c806310ec187879680371a540f4400b801e2a9c5508053154e2a844e884990672002c5528041154a0ce424c8aa715422744289801b0c920f7c1f084590326127c0428aa3050202040be809d035a1bdc32c803080832aa4551804102b619241ef83e108b2020424f817d001a06b402b40539556234c09d40479866049c0f3865f199500c631d8164803737546198d470c22)) (q (ReplayFast.packedGroup 6 0x1200acaa7041e007400080c3038a081409f8aa28023004409f8aa280230004555839d154e021c0058aa300422a8c0008aab010e0e7400880c3154e001c00a82730016013c00f8001155600641ce8aa30186002c00d8606803f070400f8a2b0362002403488470312151c0c6807b005a2a94140883c80431dd400fc20f003a046c552401d937e011439b83ff0699006e0318073004e114c08d8aa480330f9c553401595462a9c4df8001007201dc554400b954a2aac00a8019038a002c55389bf003601141a6873707e5006e555801500360b7c551401b828e052c15e400b80022a0400586b502960af200ccaab066e0cec43d8aa5000206dc37d800b088d005606180008013204c004401184ca036a003c0070001003603488a880172a0412840098eea027c0134005836e2a92001c001018609945518aa50036000c0028541154216d40a98157014e0b2c55386810f3226fc2318aa900fa098454083f310f9001600084a31545000e00d8001000e070c1328aab0672126438b839d010e1204006811306c21b9c026809f031a000c06d804300462a9c55082ed037e128c02a816103ca058c17481170ba6045438f8011002a0bf43eb8004800700040038265155612040e1849906720e740438361009a003404f818d01da030c411800300ea002c00c801d154a2a8c2a082810b6a2a8436289c1001207240fd8034803b00042518aa2803300041ce833901862aa422f8aa50032128c551401980360004542881515461504550400b8002001c5558339001a1c5c1f88075073a12640438361013e006c06180190eee1d9c1c782fd00160edc163824280170ecc05a82e30d9200ac3298aa2800700040038265155612040e1849906720e740438361009a003404f818d01d603b400188230156030c00c86ef00160f9c553400b8ece0e3c55480af07660ed411c837906ee0fd4045800b046d006e0008aa30cae2a9200cc001003600640668aa30946124c55089c10cde2a9c17789ad003600640668aa715460a24364814f09462a142318aa90cc6073403f80b31549006e05b8aa280330d0c1a280190d8a2a8a00cc0cd0d920a245514017800e000200ac1c10dba0622009c1b704b1004655582b302550036555839d02a1002e52d84af026d001e0288aa2800b00340084001800206dc552400195462a9400580050002001c0098aa70d9a2a044df804515420bb431d838a8027002c0038a81154e26fc022834d0e6e0ffa007ca4d144e21841e04007800e2a84551800b00ae2a92003c007154a002c5538aa90b62056c1a68921154605544e8874d0a260a040bd87af0372076c094813102da05fc0c88198800f2a8c0058005154a1b340058a81154e00040058a4d02320bb4014863b031606745518281000e2aac2288aa700a61f7402d801909b20af2005c00b154e0f9a005c04b154200ec00781bb1c562a941e18d471a0e30cc65b80e51a1e347469287c1002a00fc7198e6900162a8c3f38611188e03bc3ff80a3006624846ea80d901761af442b810b00420c646ef80fb01ea08ac0388107003a2a9c289800100262a9400a800b15462a9c140815502120b12009cecb149a1ebc020806d00261f3421e89dd00490056000803b001e2a941e18d471a0e30cc0258cb701ca343c68e8d250f82036405d86bd10ae37546ef80fb01ea08ac0388107154206ec5558e2b021600740058e6903b218440e38e33004238fc7238aa30e620adc0aa86150d56020413d826715420c64553815b13a2144c0568017154e2a843e682f903762aac02f88ef05223adc1408155021211444908aa103762aac55389d10a2600bc1cf80a90352293419a86cb087e059c0da801300ca005447a81d70d1a06ca00bca4d037204c411e40158a26006a007caa3000200ec025800b154a2a8418c87e70c2a164c6a38d071cd234746f68dd5078630cc65b80e51a1e34943e08ddf008e37d40828c470c2238fc02c840101b202ec35e885701f603d41158071020e038c0b4800f1c5638cc0108731056e005c6ea803b154a0f0c6a38d071866012c65b80e51a1e347469287c11bbe036405d86bd10ae03ec0058047154237b46fa810501c6000455483190fce18542c98e69188e184471f8059001e38ac719802101ea08ac038810702d21cc415b840100be3adc0cf8ccd0029005e7658589199a3b2c6838cb701de1ffc6f68aa9006e00cc29b8865019600f200acd07196e03bc3ff8ded155200dc01985371d7e032c0d0853d034a0512005caa70016056c0258aa103c619c433581b880172a8c000803b009601646ea8aa50786351c6838c33196e03946878d1d1a4a1f046ef8ded1bea2aa477980d901761af442b80fb01ea08ac03881071cd22a8471f805d188e079c30880ef020a10043ff80e3003a002c01d8aa50786351c6838c33009632dc0728d0f1a3a34943e080d901761af442b8dd51bbe03ec07a822b00e2041c00080591bda37d45508aa900ba079c08280e3003a184462380ef0ffe2a9c0148e3f1de639a44e889090976218451387990a66185c44c8261002a1cc400b82b703a603c44178e351c8e1b2c0d18ccd0419002e7158e330042391c39882b7003e0124005805f1d95007e5538029149a2a94025805905022a844e885130f6a127c0be809d02a6053c37b8801057a18ec0c9846502ca) (q (ReplayFast.packedGroup 2 0x2aac0008aa700122a8c00b8087000a2a844e082650a26030c0db8281002607b4089809d09c100265518a2b154e000c0028aa10002083c0e2800904ca030c0be400980561afc36087dc800f1adc0004005800600145408aa302362a92002c00b002a00045558087073a1dd45158273000e00440218009001a) (ReplayFast.packedGroup 1 0x154600045528657154a001c0018004800f06dc0034005801e2a8c0028a81000e06dc5524005954a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40080000000404000a000000004000000084010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40080000000404000a000000004000000084010000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40080000000404000a000000004000000084010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 91, 122, 157, 159, 174, 182, 215, 226, 229, 231, 235, 243] 0x808a40080000000404000a000000004000000084010000820000000000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
