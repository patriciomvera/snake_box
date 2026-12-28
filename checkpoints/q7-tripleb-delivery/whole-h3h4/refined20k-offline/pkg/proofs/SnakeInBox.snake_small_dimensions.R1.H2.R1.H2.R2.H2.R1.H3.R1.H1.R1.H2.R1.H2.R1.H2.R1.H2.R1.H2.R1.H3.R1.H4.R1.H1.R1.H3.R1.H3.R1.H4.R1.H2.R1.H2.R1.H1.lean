import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1857032aa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23646a899)) (.fork (leaf 0x14224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e434859) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc558a7) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xe619c32863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x115195) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d439865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c634c61883)) (.fork (leaf 0xde1b43584b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea35462855)) (.fork (leaf 0x19626c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7a0d40e815)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2bd)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742681d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be36c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x10d1d3)) (.fork (leaf 0x18622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da2f4568ab) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x11518d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x109159) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1101d9)) (.fork (leaf 0x13625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5702e)) (.fork (leaf 0x15e29c4782f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1762cc5589b)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10e1dd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de37c678c7)) (.fork (leaf 0xea1942a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1141f7)) (.fork (leaf 0x1762bc5582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x121812))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2744888d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4d897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3646a895)) (.fork (leaf 0x19226444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea1b432845) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22844c889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622b44682d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x123896))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452835) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1887092ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e638c59873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x10f1bd)) (.fork (leaf 0xee1a433863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x104a07) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5)) (.fork (leaf 0x1622bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619431843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1762b45588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744688b) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b634c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1171a7) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x118a2f)) (.fork (leaf 0xd219c32829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba354698c5)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1b434865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1121df)) (.fork (leaf 0x1422644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45282d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1101c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1121a1) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c63897)) (.fork (leaf 0x19e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x720dc1a833)) (.fork (leaf 0x1762cc49833) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b5)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a625c49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a26c4681d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043f841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe619c31843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b45582d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b43584d) (leaf 0xce595242))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3646b897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc598a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10e195) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d439855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19631c61883)) (.fork (leaf 0x1d21a433849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b23544a855)) (.fork (leaf 0x15623445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x19222424809)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca19422825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c234466851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023fc70881)) (.fork (leaf 0x15a2944682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2d452835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15687c)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1a224446889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ae35469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc5388f) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62f45d89b)) (.fork (leaf 0xce19431823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3446784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a324628c3)) (.fork (leaf 0xde1ac2582b) (leaf 0x120890))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x63e)) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2744a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1131a7) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2544681d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b2354698c5)) (.fork (leaf 0x18624c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c4578ad) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xda1a432845) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1cc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xfa1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(finish h)⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742d81d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1141d9)) (.fork (leaf 0x13625c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17626c4581b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f1ab) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102145) (leaf 0x114a27)) (.fork (leaf 0x1822844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2b44e88d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x15a29416825)) (.fork (leaf 0x1e62d4598a3) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842f85d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1101e9)) (.fork (leaf 0x14227c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235462895)) (.fork (leaf 0x11e23445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17a2b45288d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c629c51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2a84d) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x19e3346584b)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1111a5) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1161bd)) (.fork (leaf 0xee1bc34867) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe619431843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1d432835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1101f7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2344580d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2744c895) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x19224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd219422825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22644a889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1da2f4588ad) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1131c7)) (.fork (leaf 0xda1942682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452835) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b9)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61dc39863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744a81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69893)) (.fork (leaf 0x12622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c6789f)) (.fork (leaf 0x110197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1b435865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b235c4b857)) (.fork (leaf 0x11218d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x111195) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de344678c7)) (.fork (leaf 0xea1cc32855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3746a855)) (.fork (leaf 0x15623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba1340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11b806))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43a859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023f478881)) (.fork (leaf 0x1da2f45682d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c64859)) (.fork (leaf 0x16224447889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x185703604)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23646a859)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xde19c2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x2023c470881)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xce19431843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc2a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3184b) (leaf 0x120810))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1aa3144a855)) (.fork (leaf 0x1962ac45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815)) (.fork (leaf 0x1161b1) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bf)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1aa2644a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1101a7) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe21a433865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x14624c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc568a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1b434865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ae34c63857)) (.fork (leaf 0x13e2444788b) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba16c2681d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1111d9)) (.fork (leaf 0x1a625449883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde19c23827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3783f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1121dd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1161f7)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x121892))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x14227c4e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xda19416825)) (.fork (leaf 0x1762d459833) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433849) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1be2844f89b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12222408809)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d436865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b22e44c889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xee19c2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2c45682d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x15629c51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xba15426845)) (.fork (leaf 0x17a2d44a835) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742d81d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23646a859)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e634c59873)) (.fork (leaf 0x10f1a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1141bd)) (.fork (leaf 0xd219c31847) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x85)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xd619431823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de37c678cb)) (.fork (leaf 0xfa1d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10d1f7)) (.fork (leaf 0x1762b45582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a25449815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15229c52889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d21a433865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba35469855)) (.fork (leaf 0x15224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x116a2b)) (.fork (leaf 0x1722644a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c66891)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110a1f)) (.fork (leaf 0x17a2c45688d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1111c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63d479873)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d452895) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b7)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043c841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7506a)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10d197) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa33462845)) (.fork (leaf 0xe21b43582d) (leaf 0xced96242))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3646b857)) (.fork (leaf 0x10f18d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde19c17827)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842c821) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10f195) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba35462855)) (.fork (leaf 0x19623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c457831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e234466851)) (.fork (leaf 0x1021e43a869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2b44682d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1568fc)) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10e1bd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ae35469853)) (.fork (leaf 0x102a03) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x20238460881)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be33c658c7)) (.fork (leaf 0xf21d432835) (leaf 0x128820))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1aa324628c3)) (.fork (leaf 0xd618c2582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3345686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45b839)) (.fork (leaf 0xc217c2b84f) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1161a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235469855)) (.fork (leaf 0x18628c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xda1a432825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1b22644b889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1101a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62ec59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be3746d85b)) (.fork (leaf 0x16625c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6789f)) (.fork (leaf 0x16e27c4b817) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622b4558a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x1181ef)) (.fork (leaf 0x1c22844f899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2744680d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xea1941a825)) (.fork (leaf 0x1e62d459893) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1021842f821) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d439865) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1d432845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1a233464851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b45282d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1942a845)) (.fork (leaf 0x16a2944a835) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x12e25449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1131a5) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1a433847) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635469853)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431823) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1d42a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10c151) (leaf 0x112a23)) (.fork (leaf 0x1762bc5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a31461845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2744888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a453889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1a432845) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722844c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1151c7)) (.fork (leaf 0xe21bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2d452895) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bb)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3346584d)) (.fork (leaf 0x1e61dc39833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x14622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2102202402803004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x115197) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21dc2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x122814))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c48821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c69857)) (.fork (leaf 0x11318d) (leaf 0x131832))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc59833) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5589b)) (.fork (leaf 0xd619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6685d)) (.fork (leaf 0x114195) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1cc32835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a632c61883)) (.fork (leaf 0x104169) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3544a855)) (.fork (leaf 0x15626c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f470881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afa1c1c89f0cf21af21c0cb4117510dfe60483fe86fb265c0fd41bb83762e421bccb93102e3134407437792ce25a45d4437589022fdc2414373972a256c62b8958866f2afc563833717310dbe1a8840486db23645938a9686d726743f1867f0c390d3e24d8bfb09390d364cd81fa867b0cf45ca43458fba2e721a1c22b0b090cde21f84ce86632e540ff831911c22582197cb9908fa121404984a703f90cb65c8812909f206c2194cb9316862032193c12909290c965968b0e86470f1c1e181fc86430f142af83b6836b06d45c8431f96be2c945628b72863b2e7458a8c5f16210c6e041827301b10c664b5896503fd0c5e2e9896b12650c5622085308627159c293430f93ea0c3a188c37106e607e2187c9f903fd0c36293830b86da0dac0fc4309972608f45ee8238860f0d7c1ad81f8860b01e406a4303a02a409212fc25f1cf90c0612f8e7a85ff097c73c42fd84be39da17dc25f1ce9092e1258d9285f3092c6c842f78496363a17ac24b1b190bce1258d8a825b04b46c242f1825a360a177c12d1b010b660968d7e85af04b46be425584aa359a16ac2551ac90b4e12a8d6285a309546b042cf84aa357a161c00b1aad0aee14e8d08856f0a7468342b5853a3412159c29d1a050ac60998ce684f709ec66b42af84f6335213ec27d19910a7e13e8cc684cf32e414f826719550ab614f8ca685572e3c47342a9971e1c82153c40d07fd0a965c8879f18561e72151c68d16ce21b214dc36703f109e65ca84f704ef0bac19a426d8db61b745d4425f9ce2000473941b183622e42047c657011e2e4a12acd5b041e3572096cd791af604ae095871b025a2e4a095c12b172109466b48bd51ad5092e6c382211b1104d66a48d47179e348a005c00b1a6e3512005c2a3026a0a74685826f19fa0a6c676827b19ba0954128825f04da09dc125800b20464084636400b801631ea125c24b191109de13b8c9284db09b4650425f84be32c2128c2511981095613c8cce826b0a74137813304f609f468f8d211a1e342467c8cfb19e233a466b8cc9054a099c12a8ca91956329464c8135192d0a9665c86b919690a8e14e826f026634cc69a8d230542346c6848cfb19ce337c5e28ce08543348c6868bcd1a1d0a7e14f8c95040a325a14fc25519310a7667f82111a0109be099829b19d504ce14e829f04de099c12a8cbb197a32d46548cab194a32640998c96853f09f4665429d84f6336214dc29b04fa09e4666429b84f6336a13eccc30006331213dccd10416334a13cc25104de32fa128c25f04a232ba12fc26d04be327a136c27704da324213bc27704f2408480f8c6a84f3002c63c42778496321a137c25104ce32b2128c25f04a2327212fc26d04be323a136c26d04de407c80e8c6884df002c63b426d84963212133c25104aa326a128c25f04a2323212fc25f04ce407480d8c6684cf002c63a425f8496320a12ac2511916095412f9019202e318a12fc00b18e109561258c7e84a3094412a901b2032319212ac00b18e50946640824b971a31f2005cb8918dd00260048c21001509060048c1f001508ae0048c1d001508a60048c1b0015089e0048c110015001e0048bf1001500160028bb9000d08860028bb7000d08460028bb5000d000e0028bb3000d00060008bb10005083e0008baf0005082e0008bad000508160008bab000507fe5c78b8b174907f65c68b89174507ee5c58b8f174107e65c48b8d173d07de0058b7b001107d65b8800a83e32d5400541d794de002a0e9c8f9000d073e47b8006839b23d400341b391e6001a0d7c8bd000506b6459800a835722bc00541a99156002a0d2c73d000d068e39c800683431cdc003419d8e62001a0c5c72f000d061e3968006830b1bdc001417f8dea000a0bec6f3000505de377800282e71bb400141718dd6000a0b6c66f000d05ae334800682af199400341538cc6001a0a4c661000d051630c80028287185c00141418c16001a09fc609000d04f630380068277180400341398bf6001a09bc5b9000504d62db8002826716d40014131800e16cc002412f800e16c40024123800e16bc002411b800e16b4002410d800e16ac002410b800e16a400241058006169c00041018006169400040ff8006168c00040fd8006168400040fb8006167c00040f98012166c00540f78b2a002207ac591001103ce2c6800881e315f400440e9886e0022073c3010009038617f800481a30bf400240cf85f60012065c2f90009032617b8004818f0bd400240c585e60012061c2f1000902f6177800481470adc00040a18566000204fc2af00010276152800881370a8c0044099828a001204bc143000902560a08004812704fc0024091827a001203ac13b000901be09c800480db04dc002406b82660012034c0f90001019e051800480cb02840024063813e0012030c09d0009017e04d800480bb0264002405b812e001202cc0950009015e049800480ab0244002405380d60002028c0690001013e0338000809b018c002404180c20012016c05d000900ae02d800480530164002402780ae0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x128a089cb990952044a2eec20b00f20d5c03843cd84160f322edcb43168a0c9c5c9436b84160daa2eccb9d165229d458744c989922e6a2ebc3b917f60eea2e9c05700ca0eda0cac19317a206521bac37517310eae1d58b94814b084405245cf8f322e422e2c79f172114be2978b9c8b8720545c945c190262e4a2dfc001118516f654c8b98845708ac5ae45bb800a24122dcc9591729162e120858a855304ac15442b980020ae22dbc0030c1916d64ae8b9488fb11f45cc4103841e040a2d9c20b00e100be102802e836f06dc5c8448389062e620a3c221028d13462688b9a8997132c5cd44cf899e2e6a266c4cd173516c610786f8846f08dc5c9423984722e4a11ac235172508ee11d8b928b5f134c5cd45ad95362e622d5ca9d173116a654f8b988b4f09045b9433f867e2e5219ac335172916965888b9c8b472c545ce45a1961a2e722cfca951731167658b8b9c8b2f2c4c5ce4529961e2e721bcc52917390b4e105861c801300242cb42b59726206c1bc427d85a60ad46a88d53026a34dc69d8d2704fa02c668680b11a1d0ad669b82b48b37218c623886688b721ec22d424b8ae604a412545999b921eac6e5436d86da2e622cacb9514ba24244b04593889607e22c8c4d1173515362a68cb6856b0ad469f43b187623fa22c7c3b11fcd02160428ce28a5714ac679458d82aa056c14d45898f2e2e422c3c0b303d201ea2c2c21917ae08721a3cee3068e3b9203dc20b06be01ea2c1ce1b104238722c0cb9b09c213ec21f84d08aff3cb44fd8f2e8afb00fc49a457b8f7207640ff856f800a07f22b4ce57114639522b1ce291c56386c70e8e0f17de381a2afcee312da3b922aec80d172513661fe8bcb080d0f6e44f886086971a34430433b85d6127a0dcc1b917210ca65928b1f17510c4e1a8840285872e64165855108f90ade1898b9c85632e4c32a8328854314040a784d4853b172c497426f8caa1af212ac3db173904ee09d813f1259094619d8b948497140c26c4133840a1712096c3c507822e9a05bcee306963b92005c2510aba092c096827b1aee095415b82b1001604cc137829d1aae356415082c31a1a351c05b8cde8587339c67d82c31a1e35243588cf08587342467b8d071a3a34bc69b8d4085630ac468b82c3026a34aa15bc2c3026a0adc6978d43001635622aec15d1b4109466d98db10aba09446d1455d84f635cc17882f905ab05746cf427b85aa157415a8d4304f60adc698455d9aaa0ad469b8d3e856b09ec6968d2b054209f61338d1284f7099c1588d1884cf0ad42ae855f04f609f42a682668abf0214672455d8a5633d22a6c54d196617dc65a454d972a153465a85f5196515365c88cb5009632ca003ce63000e39922a5ce9d000a3a7a2a2cf5b07ba3d722a0c54117323eec5608fb88a833ee42368fba87630ec47f284c71fc50ec65cc83b08a774014120900685774034004900e856f0ac468e82bb0a5609bc67c42b1856e14ec04282b08a7714ac67b408599be0214670415d9b2a365c0ae8b9a8a6f3a441768e8e846708cc5c94535973210fc197452d823e06fc0dc452b99de023c678407b80f601c2293c35305820e4228cc911147a17244974513947a1754487892e8a23207440d83188a1f29ac477450d9726192435f816d1025142e7cf84b11f4105065c88799030e05040ff450983b62e9a0c3cb9108d6061c3cc45079722229438c846a88ff2e4c23f8505811607f227ec1d9031d13b65ce8b0d18b62c5214dc363053508f611e8b9289d7131c5cc44e58a562e72271c68d09bb227c35e44d985d61252263cb2b0a8a2e72262c6c102a6130e36681fe8983077c0f081f8897f2f1c10d44bd829e12ce08881bf032d12b61218111043912962a482470431128e0f08070820f090c0ef81070439124e5cc84e1089211f20fac4a7095207f20ebc1d7035607d45d44491814e02ac0fc448788be11740fc448592ee25f40ff41538d82054c35e4481952e2e6223fc233047201b423dc24503f911e604180d488e309cc143886288db138c5cd411382260dd2235c7951721119e5cc84a90226120a231c2e3094e118624f8bdb09310e9e2b583a6869b26741a6445b8e8e1f944314459921e07ea222c87b088910ce27b8432889f226c3ee8866889b13dc26744458e8619e444f8396888323344678b990aa20e2221ecbd9036d10ee4168ba886730ce45ca44399b9e379221bce1b0492387221aca5d146510ce175834088631924409442f98521b1a213c74310d5027604d809d042510865cd8451081b13dc0b543fb973611441fcc4f902d50e0659d838087ef1d1c1fac6fd0df10fc65cd84c9182a13321ebcb9b09ee0f5a0b5c4c9173505260a4816b0d8508a67e682291f9d0f2679683c91e5d0fbe59d8b4106ed0fae5888c4f162d0fa67838f18844f3d9c1138f6887bf3fbc1ef43e791b22e621f1c4510a4d0f8640b8b9287470e8c7fc43df87463fda1eeca6508622e521edc52f17d6149a1eac6c3184e1b12166c2cd07a90f5e21f84c887ab23745cc43d194ca17cc1ca43cf972a13dc19d43cd8cee18721e5c38d17ee0e3a1dfcf9f09563e821d8cfe30aa63f921d7cad109910eae4b18c2b12c10e9e0f18530874b24bc62b892c87473fcc1158ff4870717cc1c143a18fce1f940fd437d93320df21cbc865189e21aa1cac6bd186e)) (q (ReplayFast.packedGroup 6 0x2a82312c6250c82189c7a3862b05fa1c92398c8190e611d1661289348e7f2e541ee85f30b691cf601b81fc8e7735246a3873981ca03ac0fe47378b6207ea39ac2e908c11cce0ff830f11c227c2398c81f17511cbe7928f3680e701cc2d9472d89ee16ba395c04902991ca620883fe8e4f23544994317957e0c5a392c62f1ef61c847c487239f2e3e9a390c54506020e8c2b482d507be0be238fc81d03fd1c766fc8e0e8cef19dc5cd471b926231444994701973613e4380471194c219542f986bc834312040d085a88b8f171c099470f97261c5c40d85c28e1b06940ce85c28e171b1c61986c08e131b2c32586c28543138415046eb8dd62e6a278c4f109a91c065cd816502d51bae0b2850102d5155643d86ea89d7155427546f9815202b40fc46f790ea1ac44364239846e2f6411c46f583f61b2409946f3852206e2378c5650aea1682377c08f0d791bb643a86eb8e8621b206bc03701d6035a374c08f0d79119e5cc85510796138423383228dcf053c1fc4645863220a432240ed81de03b45d346e58ea2056443046dd90c2311443346db8b9204ca11ecb930486047411e46c98e9e1d340fd46bb8ea2132a35cc15503f11ade04786bc83670a4c13541418b7216d40d981408d670fec5c846b18e921d1c0fd45cb8b9604ca357c03308f119a605486688aa70d9c05485528d532e4c122808b046d1a5e46685be8d2b0a145d3469384e602bc0ee826a8cff115c21f845117322ca4294403b838600ec0ca443d978e0e3a11ecb9304762f2411e41b5972210f40da44c78a86131c294465b815a196a33bc4cb17c616ba2c9c4490b2511e613f847885230a4414c8ba68ceb1994330807f079519ce4498871072d19c616082b8829b00cc056814d005d19be17482b88cdb0f2c33281968cd7226c5c9466984fe01dc06a4667858a0ae2332c1bf03860c8a331c14b02a22182145c2750516219a330c1bf038607f232fc0830711154e04680770945131e26385531731197613f81090321196e01a8167005d196634282d28caf308c01f8a3f01aa020a323ca7514ee07ea322c37710460c62321ca7511c616fa320cf37079118fe3a1887510d10c7e3a7869310c1090651d824111060c7a31ec0dd1786035a31dc0e500fe036231ccf0d1e45181e7868f1e8c0b3ba477f4007800e3b4a301cebd1da5152e75e8ed885f70bec2a546019c4238d22ffce211c750bce1798e0a8af737d4705454d9bea384216bc2d71bc905760ae8dc08a6f369c6e042d982ba36ea157cda71b75001e29b82af05b2001c74345378a6e3afa157c54d055e1814726454d8a82180c71b4541866e1804711433785e617fc70642f385e615346fb42f385ae15046f342d7859e0bcc6e842cf82ba0b5c6de41f3815e1d3c34a83da82bb0b3c0ae8da8814f0cdc5cd40718416029c03c81f300e114ee3d881d10af514ae3a7889f0d1221821fbc20f14ee1f941fb43b196d61c8a133c2670c0d0a7e1338d3b053e14ec6a742cf84ce0b3c2958d3c845308a41d845458a8a0ec231bcf9d1f5918d67cd8fac8c673e747d5462f9f363eaa316cf7d1f1d18ae7be8f8c8c4f3d2c17f46259e563cf2311cf291e7918867958f3a8c3f3ca479d461d9e0e3c6a30dcedf1de918667708ef48c2f3b8477b461585ee3b2212fce4104bd184e721825e8c233864716460f9c2e38b2306ce191c5d182e6f68e008017002c6ee46098016376a303cd3b059d099e30382671a29181e6888d2885773ff415d42f99ff60aea178cffd20010b567fd900084f709ec6e242ad84f6370a005c27b0016371a13ec2ad1b5509ee30382d505f20bc413e827b1ae9181e1568dae8b1f0ab46d642bb9ffe0aea1d1cff107450ec67ef83b08ad33f6c2c742299f6e08a22a2cfb504510c067d9830085ff3d6417f42fd9eae0bf2113cf55044e15147b04227844e3db217bce8d05ed0bd674582f485df3a24177454b9d0a0b6229bc0070ad2152c74185371d25152e2a58ea08ad33aac757425f9ca6097a168ce5105a10ace72782b285f7392c15740078c0a0bec0038e490ad23962003c0071ccd181671986039c3e180670485ff9be615366f185419b9a0bce6dc82d782ba3692167cd4d053d057629d815d05e60b5c6b68d4b059d05760ae8d988a7734e4295cd111a49021665280848607328c04242bb86060aec29d900a85770aec8094303860614ac29d90088a570aec808422984523f2c2a08fc0845308a47ea430186023f242a08fbe860308a47e942ff85fe15147b242ff844e3dc217ec2fd0a8a3d8a17ec2271edd0bde17b82fd0a6e3a6a17ec54b1d510bde7558eb685eb0bd417b85371d310bde2a58ea685eb3aac75a42ef85de0bd429b8e9685eb152c75242ef9d563aca16cc2d905de14dc74a42ef8a963a8a16cceab1d61097e12f82d90ad2398216cc0071cdd0b4618082d10ad2397a168c0071cd90ace17f82b30ad23972159c0071cd50abe17e82af0ad2396a157c0071cd10ab615682f704fa35c417742ad82ba367214fc29f05ea0b641688d6e853f05746cd4085856614ac04282af053e0ab42a645fd9f8613ec7e245fb94ee1bfc3ea85b0835b2e4444b86c1035a1e5a186cb9d0aca0c322fcc271022e086a2f5c20b00ee01c22f1c89f069517862b2833a8bbf2d9c1a544bf8486044425f84ac87eb083c1fa44a38416) (q (ReplayFast.packedGroup 6 0x20e2070cf9f1f42142c25b40c38186038424b45378b1e14da329c35108520bac1dd436b8ca60daa3cac3510f29234e5a1859691a3114c467c45503f123263e88528918f2e742438378918b2c9c5ce48c38c8e1692460cf4705f911ae2f9846a917f012401748bd8be205022fac7190be902d605a81f89177260c5ce48b9815e037a2fac6ff0b610b5e313862a859f0b3c16b8439038e36d2025c04b0bea2e4202ac05500b2086245bcf33116b20647a1822684732a9c7d0406384722e4a030c06100ce086202ec05d00c60862459c89b10d91f663ed87d903f51fc6010801f0e751ebe7bf8f851f3218dc2a283a30f5e0f7c2b487f1060122c62af8b94915f3b8c6018ee4915b1d0c44c886888b3244422c48ab972a2974454c5f30b6921ce447887310cd229e52e86bc913b218461c8868843703440fe405f842a017c10d4897972638142c188959c1e3892448c4f909362fec425452d8a5a2e4223dc0370386066a121c24308f522361ae849d8a8614c2063c495018e1272357c411015a1aba29acb990aa20b2429a45639c56158c7028e0e91170774252488788a619ba441c5110ebe07fa25bc4b7174d204670d88111c3921fe13a819290f3011c0fe48719e6e3e9c7a38f9705fa216e40b8f8890af055441e485390f22af42d3485181062122427cbf30719213627c8494909713e424e4849947e28dc1c6459f8232167a423c7dd16862c62422c39117860e2a421c89b0ab920fe41f8b98907b13a441e48418f46000c0fe483f8b7a30fc2d4483d807a064241dc125092920e653a8696906b0424419c27f04291a5e4878696850f0a1c10a403990fe21ec01c80d28f2f2e640fd86470f2d20c644c831e8d97226431f44f1972a157c77644d789ae13c2293c351015e10a43cc41d99b92372c0e881d903f910f61a982c1087a149a261c6cb098520b63608c310d89024610a8091043120a62f986c08ddb0d4c17486708bef039c0fe44df913e1bb2025c04b0bee2e52161cb9909be0b0a413cd370269208e18387288b971a243a485ef0b950e1e41183868fff020c3ff8551104730141c448218a860e2240fcb91023e06fc0db47b3844207fa3d8c6470d2d18963418b670b3517f633c886a883f17f420f87b31de63c14776862484fb1ec46db8b911b46071c13e8dbf1ba51c862fe87208c4f107c3134227883e089a2c7c7b10b1d0bee3a982fa85df1d4c17742f58ea60bd230ac7530c290ab63d882ac82bb1ec413e4085810a1ec40ae427b8f6209ea003c0850f621d4c00342f38f62021417943378f62021419b42d9810a1ec416c4541810a1ec42a08e3485af1ec404282d6859f1ec404282ce826b1ec404281348c17002c30545458bfa1512114c5fd04510c062fe83008c5b1ecc316462b8f6618aa17ec41f05f90bfe20f8f4d05fd20663d98f78902f1ecc7bd48159496169a093c1270205058e0fc829b05d20eca016c191005a065a0afc15f02c607e211dc1290475204e21b8e28902320f441c81fe81b7036c5dd80d8901f26444c981fa901b032c0fe480986a20c8c1e54805973614040b3816a806b104c01a80d49007386c12e8e1c8fff020c2a883868ffb2e743ee8b430b410c4e20883128fef10441e544319e160f2421847f58fba113c44d8c4510c11fc67d48f911f291fbe7cf87a31f411fb627481590fd7132c60b84cc8fd309fc06a47d794b228ca3eacb9b09d2053c26747c980fa091410e47c3807a106c23c47c1825206e23bac5510ee91efe1a38ed71d723b021b7c41106dd1ef61d1856907be1eba3ddc3dd080d1ede483890b03f51ed6209837f86fe1002304c42906a20eca005c7b10c12002c0e38db480170ab400547b397363dcc22b8f748f6335a408c8d6a8bfb17f45cd47afa0060aea169c6870c9e0b4a26ac15909ee1352055c0ab04ea00cc06a47ad8b32368a3d5c2eb0f5313dc24a47a7806613843d2c11703210116057872880630114018802e8f472ac455781fe8f43106420e8ba68f3f108c204479d811e19541db468b8d1617b4099479b809229745ca4799882210223cbc8cd09011e56175842907791e4e343868b03f51e3e019802e81df106407780d88f171b0c09c86bc8f132d0c2ba83bc8da31b3c3688ba88f0f07fc2f484c48f0b1b2c32486c2808700c4021802e8daf13e426a43cd8c9e0f322c4cac108db11b45cc41d39262074c497455985ce0ae20c5c18b0b1102260fa834e80e7022403945338ab214cc29846d58dae1b545d447839736056427084ca8f0310a426c43438ab60d0a393c3190e4e07fa3bfc09703f90a965c887a30e2e0a92312cf031e2e3c94312477b863207fc46a89368e8b1d1449b477989f616d21a4c34903f91dde043807287370e6c1cc84608eeb020c3b14773823e12a41a745119c3620ac70e44319e220a7e7908f3284cf2e4c18c8511086104d61338135053d0c0e01f85d501a90216181803f0109174e7608ed68057036406a85d3005607f23b8cf9f15623e823b7c0d9005603520e3cdc9038e372a1eccf2d07b23cba3b5c49917f212723b4cf851f291d9e6e487b91b951d966f88df88ec7045c10a47618a7e14c23afce1b105e38723aec11709051d6e2e0818b0ab91d6617484948b7f232c2df475783ce07a40fc47559b921ec46e547539cfe0b34740441f9e9e107c7a8472591b2) (ReplayFast.packedGroup 6 0xef41dc82df0a090ace71c82b28bf310e46fd8e0e8bef0ef402d85f68a8f0c043de424783ba151c12385f885cb0b9415c47238e461c824aac5d112610a965c88899054917967cf89871f4104ce0e281fb0bde04ca2e3c5e50b8d219644f83db18922192456c3471d71105620a8ba68c0b180c302486d8846255223fc7dd115908f611e847e8f0f1f842d8c7190b6103066da80c117211e161ee819081830b643c240bf818202fa1e9c3d903fa3cb41e98f2e8f0b10e43d680b083231e143c3411b82361e1a05fc0bf0321049e08481268af315e42b3859c8fbf04bc09184c30d8e30a43c246db9c36097470e41038212040a0d1c36504a904e609c813d0b9d062e0d1818a87fb0a6c1fe4007800e18122b4cb910be6141a1efc56907bd0b3e1b2878081631f7c05882ce84bf1b6c436825e8f5f21b43d7441f8db621b420f472190da1c82302c6db0c09187636d861c87d31b6c1f4408581620212003c0b10fbe001a179c0b10fbe0bca19bc0b10fbe0cda16cc0b105b1150605887df0a8104d6058813488731f7c21c460b8fbe182a005c7df001637b470143a390da0e8a1efc86d07bd267e36d8f02932f1f7c6f5498f8fbe37a24c6c6db1e09206e21786c28a5f2e742978bed06f11c7e40d871e8f7b21b411487bc931310dc7024987924a08443d1418589d6020c1c3417782ee06142404985973a09540f6830a923315cc48c49818dfe1fb20a0c5f302a605022ffc5ff056523265ce8b29119124a6087892886b30d644c5838e921b165c630890c92fb0ba41db447594ba20a2239c47308ea0e224bbc097012606624bac1530bf525ce08b892892e33b344578ece90db3fac2ba8fec8ac738542b14485863212145ca84f705d610a419f48138d92227c436425d84ba09640fe47df9bbe07946f047619726381c709881283cb1f7c0f28b928ad715ac3b0491590b63e5a489c913122a07ea35cc15b0d71023630082fa80e302341ab807088370eec5e483bc8597106c165496f9a92351c37186e11751258e2c484cc904f02c4413496185fa3b6a3aecb9909c21d724afc1f9011a0eca3b0c44706ca1d824aec4e90999256e0b281b292b3046408b848092af05840b38310884b10944aac40b08010b2e16587fe8f670f4c50387b2804f00dc013818e865f2e640fe82c9065d253643b859a91d70acc7128e388ea70d4c0fc43b5876630141da42d1929a1682159c7530565097e3a9860d1c2a097c71486151c7a186c16883e905fa187c76d82d71de218bc78288eb0e410bee3a982fa92a71d4c16846138ea6184a4a8c75304bd001e3a98006929f0bac1d5494d989616724a5c67b147a28ca3d9c7b303f91de627b8778928f0d4c16dc2db0571251617585e100de12522fdcb9514ba050229cc5390b1508c638c85fa845f1d342f141b1846208bc0d8494382561c644268b9080b70ef402d83b2928315942ba85a2927b09c40d9493b8a020fc2192cb9d13160c9249cc67910ee21b2496cb99022a12a4241492b8afe3c723b2ce290ac6160c3b249298aa20852493c4eb16520852492c4b9097607f222bc4571735248e2f68680917b2e4448a88bc90832e442f9889f030d1cb621b8e248e2312ec4204349914a1c4205bcee31dca02dc1a4442197361cb45f08420924300140ff44df96ce1f4426f48418972210248fc7a909ee2476037849e9237194435e474181f603fc3a086fd0e32240a1faca7707e92466094884c922f3b8c2428ee4921b0da42d0429397220a4c0b2832c8ea7391c1418e4484f71d4c13d89051b7d09ee13d8dd6920b37246e58db717ce36d236dcefb06d23be2340c6810db5240e323873692030d7439448ff89d62c9c1c648fd8db21b7c0ff451589d614542d1412783be115409348fb810609fc10a88f997d2084a47bc03f04fe066232bc9330cae24da47ac8a304d6077433548f38caa1e2a478c409082a102c5d340c5817a03141c748ef81ce033c1c747d3946e28fc42480cb07110c160fc86f906090b7616e82b887c71f143e887d317262e742b3835d07c50c9e2b383268b8f24442e3472d88a21cb22d5cb990b7a314c2d541c58d0a1a240fd41c1838a07045d3405d945e0ffa02ac05d00c2015405248ed82ca09aa475cf151f4e3c947cb8f371182216a474cdb5055d06ce0ee81b291cf226c33c86c291cb19e443648e19e663cd42bf8f1d0c0d237652d83dd0801236e041821491af02bc3da48cb88a6115405948179316205a41cce1b04b238721c8c38f178e0e4240cc54f0b15205e593862c8c23226c430460d8c22183470d8e1d1c26381c5f78e048fdb2e6459484808de728dc4c58a328c5b2e742948c4d0b3918ae5c883c50782199437946278c4e18b217fc2ff0c590bbe17f862a85670acc17742ad855a375a3a9c27b1bb118b640b862c85ef205c7c54227844e3cc47a242f585ea1d4c17b8eca8fd30bd476342fd85ea3b12113c227103102d67a482fc816702cc05a47b182021ec232fc273015e05940d945fd8aa2197a2bbc89f0bf908ee5a18b930aee08ea2e6cb9b15a210fc2d745c98b9217343f447cf8852101239fc7ed17351bb6214873e8d9f19e444986cf0d811ace3a1874b0d651b9e3738b9a8883232c2204643932e190a314c7cf0c521962221c44305d2199a269c4fb09a50c6e208831a8a17114c37644b79336)))) (q (q (ReplayFast.packedGroup 6 0xd9e3c0836306ce145a2d3c87d0b4d10b637c83fe8147271440280a3085a2e745b3843f08aa2e6446c80a6850f0a0c1434805938a1404402816b02c20a6a52ccd490dc2351a4e2c42d173a2d9c3c0442d938a2d9c21649c586ca1e02467cb9305d604a44e28496819b033421f8a58819b29640668a6714ca02845c98553042a115c1668b9d17322c9c41f85010ae60bac22a8129119e1be424b8a51040a00c425d81fd14be1aa440781e50a51299e0668b9d16ce296405082cd08aa029a532c0cd173a1f7452c8457087e2e645938a65019a2e7452c845501420b345b380a694cb289c29440a78852140437c87810f6a0dfc1b3829b082e0854024802f014e09e401f83a480ab090c02a81fc8397154c0e581f8948f1a143fa49fd948e17541d24943973a2c9c4fe43f585d62e7459383f50c5a1bac53a861091cb21ec47243f587ea29dc4a0894294bf2e6455f86fd14ee0db252cc501029e05aa469cb9d0fba234a425c1291095294e10a81f900920cb2528c0cf14a1233e05088ce8b4f29142d34a4f8d1a296c5274a51817a125a527c4590de50a1e47c8286880b1be420245a796c22c8c2d3429d92220a72526c0930425292e43d8679072d290e37c8413081108ae1158ba884b71d2c49d421582ce085212bc25b04ae07f2520c1c7138d25162b2894494733ebc180497b92f62ea21a0c335068224244b68936847308e47cf41ef83de17aa216c4510345033622880cd03451006216840084a302f4064825080ab01f402a493f85da24fc19a4a318196090a4aec04b0d7922fe0a7895c912b0a0c43d80d48cd707940f1866b0db91ace6fc8895056509be44d826e8cb702f406483408a431d2c0b545178a0220140b5821582c207e20e5c0490cb503364d78b67019a2e4c3ee84510d661bac1a540cd83c615ac5cc8abf0106072c22b80a10a42117c28b836d0df2046438382150852154c2048487019a059c45f41cb8a02053c0b541c98392072c0fe4a2f8fa221d44314a2793160da43c0486390c630ec4344a259c4a254a490c82b12420972337c66f03f1262617e89889437094c0a3441f9db6107a38fc10d0e0a1c7a20fcf1d083d285636980de942719542e04a119136064227dc4fb1735283e4518152941b3bc430e4a0b811a160c19b4a09866e0bcc2c1808c883f2e5475c855f1d823bc430e841e940f2364497483d84fe20f249fc909127e24da502cb951d9a157c3024a038ebe200c2ac45bd839e16f21a3cb951d9e0d1c4e947a584fe1e9229ccabd0a71280622484ca93ff17cc45349fd8c8e18b2178c64907c10aee17882ba93f72d9c21a440b88161e7a4fbc89f13ed1c461778f210c5e1c424fbcb9512121a3452e88ab0be627224fac64f0d7922360f1888c93e717cc0a94681913e1d3436481c5123517c62f88680886b1a3421a49ef9e6602d24bacb951722227c52e897493d71fa476d49e5806e065229ccab707010a26144853893c7023c1da47378d921cda093c155024d26162a18355074d25662c489588e3f1f1438f87fa85f313ac593837885ab0b5417c40b38166052a186c565130a0c324f0c13903fd225e44b82b291fb352447e8d4693bf30641bc49bb90ee15da4c6c135055d262676d88af9de2265a3d7c311056d1d0601e841301a91c866a480ed1a8d1c463908f33115e3e9a2a0cf271e6d07566e481d51b950cde6f88337011a26242a04559937637222a3cf9f0e223e8217bc2f70f5e3e5c1df8fa70c6e151a1b8c3710ab1184e08287e10e810bd630982f492a3254417a46158c2618521d1c9510c290bc61d182f085ab0e8c16a461d931a18724eec98d1e2d265e4c68f14855b0ab44cb427b84f6265a4a9ce3f12a5263e6ea898e8f2724243c948bd917a2e524edc03701d60372486c90d173915ae0f1856a92471d3c49143e789d2162427083e70749137e34684de927724ec5cd4817902e2e7229ac021003a14d23d8c0fd0f61276621f814f09c21b5a32fc1dd0cbd22161418884928f0af44a346018096228c36045cb9216172a221c35308850bee30082fa9393054c18c456f9a92351c2b7873a90872e4c32a8842927b226c3c5414b829624f22a0c54105f5029604080a48bff38942ff47638a7e1d8a391c62f0e4510e621c854c8c030bcc21b8600853f0a7c05a427d84fa263a4cfceef133d26d633c889b1391227644c889c85570bb41554811863222aa396cd491a8e26d439d4611838a1842314c64f0c5115be00288fc849f1cb45c9424d9c363874408824f049a15ba1a5c89b0695275e17b8f9693ab17a441648af9f2e02d442d44f1933e22bc27849d39dae26da4e7c75704d5273634780af10c11e4e52e87930de5107e5ca8ecd0abe107a0d1cb9d0aca068a1e8c3d11729272e71e8952924b3e7c4928fa093931f1443b8866885f0644261842e938f374c4c7495f8536257a4e2c6a9124926ee29d8dca936f3bb44cf49b5844223f24d8c1ed03de07e24d7c3650f010ef601f803d125d08d65f4823484333bc430f898d05ae3c543178f250779085e10b8bd10431269e21c8dfa934b04240cc49a3913e11aa4d0c4390af51ece1a882df86460b7a1eccf2d1e5e0f643d947df8c921f7a441cec31dad1ece50687b290e315ec04647bd9dda267c78845058db60014441441f9dae107a1dec8710e410ee679088b685bf) (ReplayFast.packedGroup 6 0x1f443838b29157e23642e5836d1542203c481843f095604ac1a7889109f62e442fa85f3172615cc41982ed06661362326c99313160da432387810b962e520ddc64d13f227c20dccb9103722efc0dd48b38fba22ca1dbc2e307860eda2d4c11f03f913362d4858909992a060a7883c94ff2974484894a901310444044a7394e62e72464c647119129d63468a6c91cf020c473425b973a264412d4a738c8e2ca445448cf957e233a002c0050cc129c66298934939f09c44e74a6f8d1a29b6347841106fd29ae270847089e713cc27f8ba6940f28dc503494f85da253a044c43f01110c6e057831a846f023c32a82368b7f1edc2df423586a224fa119c2350465233e4678b9894d30f2479949df86a21e62052c1e50fa21dd2045c08b014913965ce89df09c9299e44c842694cb2e6c27c845109a1294e5cd845502d509861418261072d1f1e52e87c683472e7422881a2948f012c2f9881e82272e64270811292af08bc1a647c1972213e43e0493792ae24da004c42b00111dd613f8774825f077413987c8824704bc09188fc948710dc3af8b92940b07ec2f686f494031edc22c878117290cce1ee833306e50ab61568dc904f605746d18be51b9527962ba8b4880c70054031488d94a62e42337c29b0cdd1c7e228888c8cd704c438f430d861a2e7226bc4e10cd507de0fb84d68fab1f545cd45f18e9e17c245fc8bf17350a2620e8288924328045cd48a9973a168c62e852887d70fac5ce47e3933a1f8a2d3cac50b4d20be4178920904b22a45ca4081810220924e2c01d003207624d7c023003e076232ec03d0cb90b1e16383c30721058e04781628eff00fc06a44638ae6118a1ddc4eb1652020c41a40bd87860e4405e83ba866b2d9c491833488370c8c20d448389061dfc0cb4335869a252a014c33f00520cd24bfcb9b02d62f842d7497b973614a422b840c87f32e6c294845707f10fd61fa8b9c81e303c41e08290867b2e5419e8bbf067d1cde39b814f0a0205aa39bc90917291c4e2a181e301060e241c680910196015237dc7130df61cda249cb990aa22e641628492888f127c5ee849a8543111c150481989ce20622dbc96b0b6d23e608b855111f225ca446c567111913762f6868909b91dfe016877e86cf10fc1b342dd857a0b724bcc2cd1301255e6118932929b0b341c7494584fe045c3d28bdf031d24fe04083c707191ff63fe8b9c927707943ee87d1095a2e4a01ac6f9006a07e248fcb9d16ce26543fec8d318c21ff248ec647173906f61b4898b0721057e0fc815f009206f248ccb95085209e2487c081042d13360a784cc91e313ac2a185a288db2b0c23648ed8cf22532408cb951212204224ac91d0929239e0f5854301211f8e3f182d28bc70bac48f4481859a0b142408abf1731133e26785e291cb27940fe48db84fe236a467c7070fd904765c8811d0645133e3a884ce913b2ca43238b18911f0bb447183b48c57053c3728b90823b0474315487d90de223c433484f8d92178a194cb91029e1404194483388c212645c8812b0e6d1f5627c87d489272e6408b84928f8f242437945b18f8e16c2412c84f07151d966fc87611c2a1d92402c04b0be609e23e7c42905d6016a3d3c45508a61be2377c2e908a62462335c58906d90ffe364889c86033e9c18083fe818f2e440dc80c70cc1178636888e68bbb0ea424b4533972214cc373456b9736053c27984db099914ce5b38b9117360a3c22a837880c72e4c260824300c5107e76687e9083d0a3e5cd84530dcd01de03b828e8a2f2e6421f81f50eb9135e412864488e32e6c21f84f909a1102675c8a0487ff08a41ef82d487eb1f742d043798df210441a883fe86e309fc3d343298386011c0da422b865208aa17bcf9105ed0d9e27084d486171a3c057839685cb20e42b742b78d6228ba14bc429008e012414d85f684b72e74593825a847711644a541cb8b9607ea051c97912f5021e043843f0496021c21f823b03962e740518b930dd61fd2147c117106508ee043823b1275096e3238528847705840b3868d08520a6c26c41cb810e24ec0b081670616021c0e5853f03ca111c1bc87dd0ad62e4a037c09700de06f208ac11504b2084a0e5c365014626bc34682b7010e096c23884470476059405788ed09ae0a3c14b8429039508ee04380a3135e096c1a5856b1725072e29988f0819b2e74294859d03ca08ea053c89b0fba2392043c2e508ae2e6406680a70146104c0438b9308aa114c0e54087902e021a17cc6ef0bb90b965cc80a7019a0b941258b9285cb104c5ce80a3010e1a3437587f4810f2e7446b80870fea0da434787ce853b09fc3a0417787d2187a066c0a7019a117422f8176819b029c066842906ca104c20482e50152145a0bbc42906ca290a043cb9d0fea291c344894280c7021c03140a797322afc0538a3711b20a740518501085205dc22b82f908a205da17ccb9d102e2c9c513883f0a5216740f283a10aea233c25b8047127d0ade0f5866a82ef2e642808521056e05dc05342b7973a289c5ce80a304962e4c3ee83f482ef0d942148b99157e28dc46c829d0a0217844a282eb0aca05dc2fb8047068105de06683710a0214844bf8a3717322afc46c80a30d1a296c51986eb02d6145c487866b12ae082c17c81fb02ee297c1a582b71725029e5cc88d906ce1e041b18455014d)) (q (ReplayFast.packedGroup 6 0x23be7078df90a6f14dc4e3898f120a0aba062c8ef018a125a54cc6d3103529a63e286ca8607020c1814a6386460e3252ac43911d60acc527c437132d17f620885fc948b071c4e34a3594aa28d45194a0f838e268247dc55111f50b9e22982e70f511c9655f8724884f21ec2134a0586aa159a4f0c3550aca26c4298426984d209aa3b0c7db0ec1159e2b381e30a61277615789a0935317cc19949979c0a2682227c68d089d26467078a2492eb1a344ba4135826a271c4c789051319182e1f38dbf131e259c6d1898c89e31f5c4d38da30b3213c2207c60b081d105e2a687db0c1a1d8420b408587ce02124aacef3132d1fa677989dc8c3b3bcc30e46178fd2185a4a9c7e91db90bf617e8616919f0bf476e48539c4e254a159ce2705650ab61568dfc904f0ab46ff400b855a002a13dc27b1bf91f6e13d8dfe8a9b09ec00540b1816215322bdc0b10af51f5e0588dfa8a6f209c29b458f904e163a09ac1350a6d064e0c98b9a8583005416047cd96ce293a1f0cb6707c11eee3e687ba8b7f04142df4727838a2812031c01900c511365348b9a82ab11345cd410382aa040a38dc4f9153119be593866e8a7b0d5429e46fb9666214a20ec8cf1731096e080825a850b0a1420e42d185a22e72372c04b11461b0232cca770df5184632787db0cb109863478260866713ec19945f1921617c22f3c5e70e15135e0a989e0894f1b4c45c446b92121f5a207c60d081d105e4e58950881f25544a843e7826a163a0b9cb931c0e10dc5494171972638142c18a9282a310fc25340c78ebe0d3a059cab1160e2c2c581898b018e02cc347890081672e6c228815117361144059889f17221b9a059cb9b08a205c41078b9b081e1bbc26b8173016621820b8cb910dca132c5cd845117221d3426b817108d60eba0a8cb9311362ad2063cb9b08a22ac42b28af9160e2c2c581898b18b6264c4c88369101e07142f78ab30f6e18443a781371722054427c840f14d216241f38b990e3626a4522896b03421c9c1088a630252031c20b8a0e8c2307142f7820517361edc3088b9b08a2154c322893912fe2e4427d8779113e061c4e446119726184422f4ab58dce25fc5c884fb0e9a1c642354a6392ca2e4c44d8649027e170453181f695671cfc553852b17212ac62108b9495571d341ed474184ea1d02554cd490dc6351a41ac0830a8607b441a4a71863229c43bd48e18426096612c85c28907033c241447d8c722382067c0cf08f90b1e1a882c6927b071449e4aa7973613e445f4817973a260c5a183ea87c3115c2288816834b1a345b387c6833b06740d283e0954b10a41894a9b9e3a10c218ac365062921a64348c3d10d529a6270814f0b21299621b808c94273c2c31c8a6893ff2e7433c87f48f7337246e589c50bca1ee4278c1c717210d1e1a384f1136d022e12283c70115267e2ba85650b4924e63778a9a889b13e422645318a8611442984603936e267c4b886028f771d3449c42b19726229438c82b08d0f2e744cc87fc8b171a1c32789fe882f105c3dd449d957e1c9a207cb9b029e2992140c54f0502103c2c5445f88a21272081c45f020520ae13f84ac895304842548498893b07ac24e44a581061292124c82b04922e4a24ec355093909de5ca842904ed268e3ab85ea834f2d0c5094193829e00f427488bf034e064a4c0c4570dcd2446488892292cf2e446da8599154125563b289ca90ff268c5c8475f89de13d45d34081864602040fe40c1818215ea28ec4570aea14741f542698ebe09a45cd84f702d51d7e4658b9a8cd726045cc44a785c2129c2234619882210b230bc6170c3225c476d464587ba29741b284d8855f209c157463190ee18c459b866a8a0f15d4387443b8e9a141a0fbc96912ce07dc21d86448a2314443af877b863225543bd421985fa186c76d83e9043115f643f857c849f093c15948e9826a23a2550cdbf138d27d60e289f503f52a7e209842c8df703ec07f81050fca1bea2d9c4fb12fd01e603c85b2851b0a3414a8ba693f7212c223849902562a621bbc90913f509061208376953b0df44f688e30cb207ea54dc12703f12a6627d84f708d62e5254bc0ad0152049c0fc8442952b227c2134a939c2638a22fbc0290bed274e5528aab175121c60608870930b2e54766855f13a5167e2cf8b98830b2c9c0c2490d86d20d5448640a78d62029a440c4871309106e1a8841a8237042c08d481591022d8440a411b821a046a548c7dd0b4519be2758083071112762b2849c8b3f04642cf8c610b590b06160866e951f2e6c27b816a951b2e4c44d86550eb52a2e07580d28f5f1ebc5ce4a89973a2d9c4ca867e950f012c36047b388521eca28ac5750a2925d65ca8b910be625d2235c46b172114f629e83149087039403f80d28f0b2e4c3ee884285b710a43c28b94857f0afc16d42f7918222d417f82f693c321044f04a85913e1a344ff4a8383f61edc2f8487f98a624c209fc1530d8204fc0ff473d84fe12cc39e887e93f326744cd86b0889b10fc2c841bf89d206fc0ca418988ae11320a3cda3030606240a3481981d611d220ec41d10311b6636c86df0e4d20ce1ee8a5d08051576530826e862b159418a41578b86055c2ae4581973605642c045f58bea2e6a181c41106050f4621483d08c9b13ec17683328beb262c1b48781172a19344c989910d62) (q (ReplayFast.packedGroup 6 0x187c2388b991efe3ebc36b8fd70dee2e54766855f12c222bc7928f3705de0bdc78e83e11e162e6c0a786f7172a157c7188da302ba0d943e886290fb605c44e58eb91d9a25844578f250dae3f5c7d7841106a22e4c2388f7f17320f242c18e050a9a183c1d182fd07d2187c4da8f91038e1a342278637112e3b044c2841f1f3e3e8425d84b90dce1e9c2458489010600aa17bcf3f11820bdc69b885b112e1c8c32086ca8def0d4454784290f4e1e6236bcb9b029e0fea238c14f09c211c21f0c36517262e6c0a78a6b17320d44373845508a60f8430c444f889e1f444d382af0fe636dc3f18831045e0d344644365973a0d945cd8b9d08a2159412a46879d822612320cf9f1f421dc425d856e8c7f2d8c37d428989ce0a2231bc7c511360a2a314c63f04f917765cc8abf0e8e1d243cb410b82160f62234c4290e56257a218c23915822ea220fcf1d1e22190438843019d9a2e544f5846885ef0b5c76689611e163e445ca8f1d08d23b047928ed71e6e0bdc460843110b626dc7cb824d021618dc2f2830086fb226c4fa436f88520dba1a3ce0f0fae2bb44d3432d932618a212fc3dd0d8109267618ed7068d001e2af8006821b38741248e1a816f008c01080b68217042c0868916849b006400d80b684330e7c26c41c38822020c3fb81b0836b2afc392836d095610fc42541b18106253420e40b5816a15cc094881d173a107c1b4832d1e7e163c0258b950be636dc6df8a410bde17a476681c716523f5c7c88b9b1f5e2c040a686d709f20a4c3778f7f1a6e3ae452381b51c62157c0e183d3049a17940d8880f041e154c0fc41b19e161a1c57e81b106fa083c37f86f90b560c4c4c385dc8363348c2c787db1b6e153478e821904be06c44d383b70ded1a1e7188b9d06d2348c2c787db0fa23f5c2a686871e3a086412f81b115ce0edc39d46f78e760b62343cb9d133229ca299c5531271107e20f881d172a17cc5ce853288d3157c457441f903a107a196cb950be617bc40e8b9d16ce1a3420f834d041e20745ce8b670822012c0a680b50fa22e6c27c832d036a228c145828f15d21faa20fcb9d16521f441fc42f188e611c215acb9b16521f4431488d90c8e10744cf843f08e211a4448846102560bb41fb85bf03f506de26487a70f6902d605a84290e56140c5cd88cf14a61e9c14d8798816b02d45ca85f3103a2e7429941838c8e205a05acfaf173602d479f8d230b1e2e542f98db71b7e29043ed81710bde17a476681c71726226c2a68e050b06183c40e8b9d0fa23f5c02586871f223c7427c8b010dae207c1788f7f1d72157c30a861b079234dc0db81831a46163c2a68e051726160c30787db02e23ae430a8ecd172a157c30d85f31b6e17bc2fa880f1b461c5417987d71c1e107a0c1cf0b07d2187c16b872310b6230479b8f25115e060c4b041b7973a2ca43e883f88307272c5128e311c1e02bc4d382af05b2263c6d18d490ade060c35a81b70569107e51285ff083d1b5e27487b50f4e1b5a05acd230b1e2e542f98db71b7e29043ed81710bde17a476681c71726226c2a68e050b06183c40e8b9d16521f447eb804b0d1a2d9c48f8f1d155a3e4478583c9173613e440f82f11f5e22fc5808eb91efe157c30a861b07d2187c581899b133a0d3437b87151b460abc4d38e0f144a25844578f251e6e0bbc391885b016a2a6c4db8ed71d8217fc69b82f296072e745b38b290fa20fe238acb931a9215bc35a871505691a1e5ce87d10d0e29ca580cb9b09f210fc2264aad973a2d9c4c583f894cb2994204481d9736053c1fd439b88de0e6a178c2f11725146e28d808307111bee51d86fa85e317943f781c3036e0bc236acf9f1f4208e43f78aad0da90bc640e82f095f712ac44846cb934e1f5c16c8da30d9636da576c9af0add299615789a114c92bae69b857a95d306041824ae7934e1f5c16c8da31b6e21d423f47919dae2b720dbc04b02561e440db4439887222d2570c6031e2124b66df8a448ec31f445ce44179c0e24b45c942198ec2105c4e5821895b32b645cd4adf815e09aa3d7cb9d08a21eba56ec9b70fd111ae3418b6708d525564f5895495733b0455c492d934e24b256dc9a7087126466fc899095b3140445f4ab992a62ae256bc351008916b646685ac8fab2e6c46887d495ab26743234ad3947a0d341bb4643920e190a235c99508d52b460fc86b906e12b2e44f88288c7f227c31f8da30a6d02ce27680b31631255645787bf12a91ace21b86b2925b383c45ac43711d515866f88a5488fb11f445a45578ac2155c5d3415189ee0542197c92d065d2b2634688649043020c41048c991922e72044c4f9011126c60b88df10ec9233e5cd850112fd1d4e76088ce8a7f09fc08b84e108f7053c23d43158a7e0c5400089b109c21d4a509cb67089d1d4e0ad87ea854b1d0c152446b947a11aa2a5cec30a9511f623e8a1286af0d5c3a948f3913623ca526c09914992b1e2bd89a10fe21562321c8cd0c852b1637c87b4958705a43a88b9095631abc55844d78be6135c41444c58cf2131201dc14f09d200ea560cf9f155a3e82458c4f70b5d02de05b88b0957702a441149678a6e259c6d1490f848a243a305cdb50c152ae6457895512e23b5a55bc57b01192ad60ac827104d52ace21f84f712fd13f627084fc9563154c0fc42318e9a08c24c7c41108f1) (ReplayFast.packedGroup 6 0x165a1fec42907f914b61758503092d13462e884d0853f3c741e4829e8a370efc7bf450f8fb2058227fc3c90a81085e10b838d14620e2226bca5b0e1108f600c8b9300421aa45ec823c81f313fc07c42c3973210fc161429385262e6a0d3c1a7172512e633c84b889a31b3425544bb8d9a275225cc89b0fbd116e2e5867916ce116c56944b1933a29fa255c5e90b6d122e3f880b084ef2e54281804904ed0ac61588b9289131f741a544798c960f52158c7e10561107e6f8841d1bf236d45c88da3055e107a238ca25149e214a0c1cb27030510c611c843114ae2b2a234c68316ce1552103c2071e2102ce32380b288c318b45c9444f91b22afc4fe433594ba242419a41b186a206c221cc5570a6110ae20f842b08721eb405840079d9a001c5ca4141972205045ca442f9f2218d2215c8b5083f38147078b9311d6280c52a441d8b1e259a20bcb9d133617621f1cb9d16860f8a1f4c1f906ae25f21f1c9830b2d01fe03f83c7071d0b2616487fe84930aac16a42078492081a1f0c3dd14ba0c4a0c8ca5d0cf606421efc1c7154102160e3808487370efc1b2432d9f0a0cb21cccecd172a157c30d40f19d7203c21c5c9bf13861d12113cf33044d0d9642d8632865b216c7cc43259e4a188a17bcf251e710bc62a6860e85831534306400b8016183215bcfd70a8908a67eb822885573f5c1ef42a596ce2e72151c4d71721086660282188027004c55d4299802e0b0207cc57101f10a4e0a78a6a852322c45cd4281913e1eea031c00d00c509b61ad867084b70a945c8423384662e4a125c7eb173502c610680b083db139c140410383da040a120c0fd04b508fe4aa8300841b14dc3eb407380e607e2015c02b1735021604289c684130fa431042079d721a1a015c6e708a200ac1f18a8908aa114c1bc41f18c8e19aa0cecb9514c20dca0b4c169095e1cea078cec1130a3c4205ac68d11361b7203cca3d0ef500ae5cd802b01e201e4229845506f210fc5cc8451173a115c20e88cd11aa2ca438385ab0fa2114c22a831d09be02d40f888a31136228444989e517262d4c03882930a1e223402582ab172a09042ca40b590ea11445ce87d116ce0a8c4fc867e80f300ac56b8b9b01e200ac057819d00f22e4c03888d10066104423c407981e2115c5cd8451173a10fc5cc8b29033a1f445b3867f133626741b48941005609d4229845502ca149c5108a29082202d403c82310e4e0d3401f8205060901e65ca889b04ea02bc53784f902ca20b445381530c76035c04783b703fa088408f852d0632098c2ca807905da06d64688497006625da0cec02b1736081c0158b9b0cbe00ac5cd80f108a22e743e88b670cfe1cfc22b843f17322ca418e8b3b1682226c2938b951452288451e863f06d202bc53784f902ca06d41318209009617bc0a68ad311a21bfc2f585ab011e17840ce8aa3085d0826367882d07de1a7c4b18930840f197c5c941b5973600ac07888cb14de11445ce87d116ce19fc4ce88771336204c1b48457064a10fc5cc845309f2059429689cf156a0814021820704122b4c4b1832312f20e2a0d8c0af054d05c652e89f481e32e6c015816509f21322070c58909a100ae5cd802b02e206d43d381c3087e115c070836506a204a42b984f903620e641ce84971732020c3838b29082204a42b985ab083a12c416683870a9e083410480f1047d06c620881b083870d443cc41b580562e6c37781b50aa608520dacb9b09f205aa0b8c365165a03840158573173605c422b843f17321c1c0da4171973613e44bf40e180562e6c377836501c22d9c0b8845506f105c65cd84f912fd05a639d84b50e4103e614c800881c32e6c01580e101f21154377837881f32e6c0a784f902d503866d1815d0a9a2e6c0a781c700561bbc7c884f906ca1f447188f1d16023dfc31487db0c1a3ebc0b88b951d9a157c0d288bf02d61fac529856b07f63c2c75c867f0f4e139c7eb83c906a210441d1899d13361e643cf8d370c36213c215816907d236dc07c861f131a03844d3856313960ad4792841f130a3b0420b89b5156105c6377857305d6092c22a846882d3053c14881c10f81058636483da80570d945cd8b9309f200ac43a8a1302d2142c5628161036d05a60e18fd700560d940b482f701062e4c43a8a1308220d441e48f0b1e3a0adc5b28b610f022c045368e311726160c7028d3707ce15343078eb907463b345ca855f0c360fa430f887514263cfc7bf82d70e0e2ca47d7889b0fa2299c1cb8db70bba36fc3278a4510361f6c0b889cb056a3c9479b88c110b63e44391823984722b0413686d4856f1c1c59487f5145e1a143a585dd02ab11cc0aa41c386ca2e4c015816908220d4417b8083056e2bfc3838abf03860bc45cd845106ca00ac0b482f7172621d45098351082214f428d839b09b10bc63f682cd10410ade3fa8a2f0d0a1a243a582b70c8e0bc4466841c85ef2c045cc42b59d722e54766855f131105a61b28b93065a00ac5cd8087172a2cb43e885cb05ee1c1c2fa8abf0c8e0ad4392836d133e05a4255843f1122118409582ed0b7e240a17bcb01173100ae1b28b9b00562d9c1a886e708aa114c30c402b973600ac27c88be805738c45c985831c0a368c0ae854d0c1e3ae41d18f911736053c0e383650fa23c741f08f0b079226d43148d230fb605c44e582fd07d2))))) (q (q (q (ReplayFast.packedGroup 6 0x198c1fd428985e63134063868f15e62264430874f0e9a10845ca8b9b015a17cc129c9e10c8a00041be40c781062bcc6268af915ee131c13f8421172a2e6c2288289120204f418e83c50782031c53f8252863b2bdc5798355120210845ca8c4d15f2131c428837684a70c8c208876e818f09fc0888a4d042601b412980c6862b2e642498ad085e72e6c22f42818822208209ecb9b027909561df862c827b10842b2845106aa04f45b38254827b068c5ca807100562e44179874f05022e4c44c813d1732162c34683150a1d04f6038802b17220bcc3a6874f069a2e544848281172622643e2863f0b161a3409e8a35113a21f41c042f38aca11441aa82f316ce0952179c07100562b245c842819736281213ac883049d096e11f8971115d093e56e88ad0c0508c630f87bf0c4507c631781f084571cbc31788c103e30adc48a871105a90736038802b1b6a368c69b898d0c162e4471881cc839f2e443a788bc839b381c127419d9106187445687bc8263045c0c741219722227c0a0407180e2149a06bc74d0ad101c6038845f173501c65cd81cf024204c40e6863114ea104411087c500562e44057827511322e540ce85f306a20f8441486bd0c76035c04781fd00e2141c1db41cf973210fc3c141319736056409884e1087e132a098cf0b172a00ac5c885f3039a2e643b88b9d024208c47bf8a751b6a1d5412d8da302ba2a84366882702621f1439f855f1d723e4405788991d9a160c69b8349131a3c74307835107920f8430a86bd0c36023c0bb80711c0a1c3c2fc8575144a0edc15a872d0ae205a41778f2104521ef446085d31e7e17fc19a82f280e30d445ce8b9b0ae60edc03841cd972a04840158b91015e22642088a75038607342c08b950be60f844e48824839b2e640158121172202bc13a8899172a10440e18a750be60f8435e8153105a193c18c83ab104a2b3c566837f00562e442f98b9d04621f140578b67082e18fc19a881302e21b2437a886f0b8e00fc0ff863d039e07343718731070208aa0e1c90906fd06d62e98b950abe05dc15a872f0e0d06761a4885f07c504f65ca8909159a25a445541398b4a0c741b48728824304845cd871f17250486293802b17362e4c09c8b95172217cc44f80af03860f741a88b9d0ae629d435b83b700e300ac5c8889f015e070c1ee8b950be629d40a98acb02b209d42b9807108220dfc26f89090502035c31d81fd044204844fb831909f60ebc4a781b482732e540158b91173617cc44f80af03860f740ac8a750d7a27b40ce858117322e6c53a8b9514c200ac5c8889f0be61af43288b9d0c861b240a98829049616242708139172a2e743e88b91151224241d78974827300340f88275015e00ac5c8813d09a204e436f83af0e4618f20f8c1f10cb221040fd83af040a23420f8cb9503fe0cc446a81f08e4700cc46841f1921607c43db47218da62b2a319cb9517220ebc44f81408a9b3c2c3de854c88f308e423c87ee89171b8423a41238caa2d0c39940b191d6122c475866b024602c2179cd2305e513963198f910ed1120e4c6866a868f2e64270811709061d72127c347049d0836307820d135e1d542b74123824615621a3c3470eaa17e21a1c3431735103652e89f287732e742a181eb09c90cee27b833a868713dc0b542f79736103212bcf1d07920ee20b4c2f70e4503ae6a3872102d203ac2a48257078a0d0a3a5c32307d10d1e69b8135068d09a6138815904d11d261ee882c8e4727bc1778229922a0d94114424987923c7456e857111820bfc3de82488a8b151431647159d9a27ac343470791821ef438a42499e4222dc38442298c5a08a412442bb93ae18d415b870705751c5679088b705fe1c22388c62d05551c264eb8635056e0b54383c2ab0a3718b4319851b0ed11bee3e888ec8def230436ec9150c591b5e1ee89e280171b2c00546d5855a002a366c82700151b2e1ef88268cd72b6c45a8997056518e605b824d0db506ee4c181bb0e65153631c84ff0a9915fe39784ff0afe19aa354ce07172610dc1784687972a157c30f467f9d9a2e54441867e8c3b152c57045638ac624ac30e42079d9a081a33fc55f15b919c62af84f08cd73c2c3de448995860594009442b9be210aa009cb6709110036006801287bf163c1ef841c8c6f182c1f3892c8c673ea451c42299f4e08a2316cfa7147118a67618952856f3ebc15b4325941a0c9230ec61d0649187e506861e8c47187430f4621941a18822b1c61d0c41083610685628c1f269c2b146038c061fa2306c6031e2513c64db8f12885713c421541b7836e2e6a2abcac70aad158627885608307060c5ce45418a822e6a2faca0f01810a66008829880c7008403144f1810a13c22f0c2f50731177620783988bb313ec09587588ba337c43f8880310e116fe27d897e8a1337246e581d50a11072e32181ca8b6f2e6c27486b904950f8e5ce8b2d0f960f8a042c0850839022600f801b023e02222d5cec10f21165615a8570882f2e745b384168aaf2e446db855680f3242403c44d589c210fc26a45719e3a0f24397456b8aea14c22b0c1c70ac108b62b9822d0765155e0e389dc8aab115c5474531973a14c42d0454d879227ba140cb6705020cd216fc57309ee0bac01482de8a8b3dfc48a454189ee10fc4bf453d96422af440a4513957e2334289453198c2) (ReplayFast.packedGroup 6 0x1c46f88351008a34dc1f3827b1722182c3b28a85101620047028e1d132105a65a180d70a4e3b341a88f0b1e3a0c042af81b51d72174c3de8f21008a06d42088b9b01ae02bc5a181c306a201c4041852707923c2c1398df1018e3c747c88d3707ce09ec160816901ae05645cd416991ea08d41448f7f049616240d083c707860a4469b83e700e237c413d82c114ba2e6c33d87df147a12ec28887ef02d205dc2f0876515260a9c30542918ede0a44702880b12b62a145c842a78cbe38120d0c0d70496162405789df06a20a2413988f5036a10440e18083189a23fc1c882cd0cae2594153867b147a146416d83a503421a9457a82d30c8d0a9e06b80af0496162420881c304e6195c47a8083018e313418d877f074a287450f8a1914760fe41f7848b17210a4649286db02d205dc54985e0851310440418473049508d61f3827b05822e647c083bf02d205dc2f087651602182a0dac73f01ad047676681b481af035c5c8811d06a2089e5cd8729035b1e9c37341258d42121208ec1a501ae2e4408e8eb9154d047606b8b91023a2e6c27c88be823b0494626868d01ae2e445b3889b0cc636dc6d18d37131a284c0d68e31018e2d0c7c885750abe24241138665023a04440848323006e06542c481630a7a28f443986ab051104765c88665078e3c2c0158df11b6e0ab413e87651396071c3358ab90ae23c741e4840f0c2e05dc13f808308220d4411a8f7f05de06640cb8037124a18bc1e186db1e162e440e38b9b056e13e40f684db05aa04741558e050c5a268448a808d0521058e01b8411010609fc4c786af090a19a41f9816310350a4630e829e844f2d0c7858e3101ae2e440158df11b6e0ab4092827d0eca272c0e38da31a6e26343358ab90ae23c741e4840f0c2e05dc13f81ad010610441a88c4d0d1a2d9c44d8663046a3dfc17780c71f2215d43ca8ecd0ba61ef4790829f122a18d415d82b7044e0b5430382ab0c0a18b47cf8fa10ee2190455781911a460cda11ac473022e19b20d6c0d717222c045cc41679d72157c2d5412597360492021c1670085049606b8b91024a10fc27c844c824b04942088291010606b413f876e835b31341788f3f16863c74153855f01ae36dc5c8802b1be21b5471882ad1a6e18dc3b289cb024a2a942f083c91d9a3ae44b0861f1efe0b5c5cc841106a20a446918083035a3dfc5cc8e3101ae2e440158df11b6e0ab431b876513963ae44b0855f1a4631341788f3f018e2d0c78e8f9116822cec00f89af124a18bc11a8b6115c62bbc15b82d5055618b448a88c10e5e22bc56e8f0b0ba62364335883f05e60b6211acb99003e24947bf85cb0abe31341788f3f018e2d0c78e8f910fea1a1415b82d5055618b448a88c10e5e22bc785894314be203a0d6c32311fe31341788f3f16863c742af80d71b6e2e440158df10daa38c41568d370c6e1d944e585e107923b3475c89610c3e3dfc16b8b9906a210440638f91046a2e642e58c4d05e23cfc69b80d7172200ac6db8e31018e2d0c78e8f9116822cec2d38a5f101e0c745cc88d91efe37c415686370eca272c75c89610abe2bbc02e883f062e0bcc0d682d9060a2b7218ec7f50d0a250a11acf0b056a09242b885d31182245431a82b705aa0aac31687b90c8208d2182c5610ba50a9e0928351189a0a9c178cb670169049606b8b910d1e1fd45b3835115de2b8c57887a7113613e42ba85cb024a02a427c84430df20854529412597320bc4095812507ee1be426c80010e6a221c1ee81fb059a0df430884cd0bd205243d142f18f4e02a427c85750eb21be410a8a528523035c5c8889b09f2292c14887a70a410a4643d8a1308220dfa115c5370e3a17e46f8831d055d06b61ec85e5045505c617882c10b0637c413d413f8be6020c13f8899168615d406c83e10dd22b2c1db86e10c761b8c19881fd0a72088436c40bb81760f8439041218cd20c1406986b90082269206bcb9b01ae2e64270813f087e05c444c8b0109a616bc14886bb0996163426c83dd1352048415188df121625242b4837c827f05c453640d782e229b413f8b9b02e210441a885f301060e0444c8575082e1e9c203878101ae25fc1ee813f09f62b2c29e81ad090a0c8a09fcb9b02e2131c09f84fb12fd04fe20883510be60f8c4b2813e898f05c4208835107de0f8a242c0371515105e208837e87c7101c4bf84fb0dd906d675c861b03690e065cd81710442226420883510e5229b420387a707ba25fc2f980d702a612143bc43358e861d4441e418f89d200f40c742f394b22aa44b789d3154623f20d6c35114da13641ee83730d7a0bb43ce413f86a22264536837f09b21e9c1ee86e7027e1c5c0d640d78be6242c48381c309b21e9c1ee897f0dce0df427d80d6846b0b6433541d789c21e920b8cc4d113205c434186250d4211d20b8c08304fe22640b880370d1a104440c80d282e30bcc6268b6710621d341a68b9b142610440b88b671132007c0eb81a5189a08d42c58647098d075e0418b99034a20220b8c3310d1a17cc1a6857506ee0d4419a8221121222645a08b3b0aea2a1423a8171081a023c0eb84b706322b34376888e866b07f419182e30f3a2a12198cb990aa2145a18ec02b1b690bce44c8c4d0bbd07c62b8861d05de0a7c0f8428987de24c2058cda30161031e063868f15e631341448b911136)) (q (ReplayFast.packedGroup 6 0xee210fc77f126507c61bf886d082906e60128b9283672e742ce82e10bb506ae2088a6283432e743ee8097121a23fa0c2c54306aa0e320afc7dd004a165a039c49106ae01ca00bc02b1be234dc31b871d038e035a00acb67173a004400a8487002e0c3209cc4490f0504b615988eb017615ea08fc03f007a281a08dc38d0ede018440640c784e602bc25380d48163117c5cd40a39b6a368c4c6860b172237c420f8437016102765ce802507e9017e02f8346812f025c5ce409b80e237c45c98d3707ce09ec0b984371c0e09cc512871d015e06cc30540998abe22ba04bc025152102565ce8b27101e230a049cb9d0fba00944c58b670a6101be274865c80db01a404a82710222024c0378457173601c427b8083043a0264036834e812b024c037845717362d9c0248b910fba0094418809500f2108204ac11117321544041827f043e02643ae409380de2e6c5b38049172222643ee801f0036024c3a8826510c220c434886470661024e0378457173613dc0b540798c8e2674298407589d615442cb8ad5173101be5b380250fba23c45cd804917222264041807900ea09cc473809107ea077413281e913362674364806f069a0814044407580922e4403c808316ce00943ee88f11062024c3a6827f0222236c526806b069a01d42d040938fba2d9c0248b91106201e4041802511e22264434828301222934035807507ea0d3438c87870232084c1438258811323441a1406f804a1c64037878680f32d9c3ee802500e204f416888310b46266c4ce834d0ff21b242d8406b80da01ac10940758a46147c3b5406f82322382024c04900d30d443c040498092140c3ee802516ce02543ee889b00562d9c3468089009220e46f8811f0a063e4400f801b132a262c4cd899d1e1615cc2b28e0500d23dfc492806f08ae0d3c04980970dd62e6c1e48f1d135e38c4178884f1b46063c6db827d1d720ab469b8765081e1c744c689cb11d6268417e8ab9011a05dc0f8406f85d61f7444d802b16ce1a3404480490106047c2818515149a126c5cd845508a612240248b670fba14544a0850300d22e642b6855b133a266c1b4802b0106047c048806f00ea0bc442784b30372044427384db013a04b403c40958de2159422b85310ee62e62044c28304e6219a03cc7a111fd01d613181e902bd01be03a809480d302245cd404985d600ac041811f0a061f740128495092e115c25784b500d22d9c5cd84110f4e114408d84530802208c2128139001a085402484eb00de293404d869480d3115c041889b0fba00944788a4d050609cc4338a130d1e2a9202dca4d0222125c036821280a320b436b86c6809f263416c8da3014e348a012cb9b00f22e545a1842905d600945c88503005200ac19e8277046a15d408d829b0f120ecc02d80d1043606842f1809301321e9c468804f00a208741418a1307f9009644d822900f22e546268025139a1d445cd84f70f4e05aa012c079172a0dbc1148235189a14ac44d802500f22e545a1842900d20bac0638b41167615d4509822f0d1a2e6c141834d0c12104427b88050a52023c19f86c70d7a06140418b210d4206ac5118a17059a0cac3bf80a3126908d603c8b950a4d086e19e8029043500965cc8b9b168615d403c8b95085213dc21f85e305d6127c2fb8025123108a65b38079172a1e041a8402587ae10fc01287aa80d32e6c2ba8b4300f22e5422b833b0bc61eac27b82eb085224642fb816b004b01a4012829a83932e541758297123106d6011801f0392286a0d0c7cf0b5214b20b4c411070d059603885fd0eea0b143ab413f858a17f2039c75700e5025604a8212823713e422a883a81af34dc6f8866b11d60b6405dc10d05c902ae0f3892880f3035c1a88045034a02ac06b8273015e020c2088b9b06a220cc03c8b91114a17cc1ca808f0b0e29d43678acb01761cfc351869f117200cc01b81c311a2119c2be853d07dd02ae06b8b9b00f22e4439f841101ae02bc0e1808304e61dbc3bf835114ea04fa03cc41116860d445cd80d7015e15d4419827302ca13e447a873f05262e6408d8db70be602ac1ca808f0c920edc1138963034201e40b483c7044206d2055c0d7010610441a880ab02d201120dac04303f905a65cd80d705262e64057816506a2277c380828f034223441ce89a282372d0c0da8f0b1736035c293873f056a15c420880af05263dfc5cc81c700e209cc0b288f50cbe38140b48d3707ce37c413d82c106a220cc04183c9018e3c747c886370eca1c742f0817705de046c2088083015e09cc70e8803148608d440085470bd208a428288c10ede00dc79f867b1532037a08dc5ff134229d44c68da30522031c7c8811b09721fbc11488c11e7e2d9c2898288852303540c6824a851312c405342359c3a200435f839506361dbc36f8504836b035c0388273015e2e6c0da816511ea197c7028df11a6e0f9c13d841106a220cc39f8293038e2e640e1823501ae01c413980af173606d40b288f50cbe38146f88d3707ce09ec2088351106617cc1448765152638740868839100215bc1ca8d2301090a260388b9b04e602bc626816511ea197c7028d3706a210440418df114ea1af404788010b0e387451282270e021c744688135015611a46d142359b6e18dc3b2871d144a11c470e810d1486263453a88011b461e2c181849c836b) (q (ReplayFast.packedGroup 6 0x6aa011cb9301f200ac32f8117173204440a6879b0e562e54056804300662d9c1a8827f029e260420580230106242420881ed094a1abc19180730382252c22d8359032a0b344ac405581561a340a6879b009620b402a40ab9726197c20886af00a6116c30086c5033215cc047819f0465018e208871280ab1044029c0ad006609fc0418a150d5d008e5c981fd0ae608f200fc1a3003e2e4c3ee802516ce2654015827f14b61e14346812b00462e6448f80830162040c1a58a1302fa150c026841106ba0e24029852308ba024437c811b0d4e0dac11d405396ce296c346801f1726008c5cc891f00561f7444d81a70162284c0d480250f0a0d2c0be878d016a2a344ca87371466252c51d888511120ec4154404d88a21cdc3794023803e2e4c3ee889b034e2d9c4ca802b04fe045c270843f0aa211ec011891f01060a843b182130e6e2e54292825d0fa610d2011c02b04fe138408b847b087e031c12e821300fa145a00fc01f1732276200fc01f03c62e745b3899503ca14c42ba81290046007c0f281e309f22e744ca8b670a62077c0f0846b08221abc260830711a2176c04f866f130222a2011cb950e560b9c260401f803e008c015827f029e014c09384f902521b9c1fd89630f4e2e744ca8909010611ac256804c80a709fc0a78b99019e045c2708661033619dc01980aa809b09fc20886af131e1dbc183811f03fa0314039851c803f01340a6804b0d1a04a40158019004209fc00f805509d609140118053029e0fea029cb9d132a2d9c4c080cd0af2228c11b88a6809b24e4015827f0f9204243d78b67132a0064010801f00aa13ac0314023805609fc5ca872b024e1ebc4ca8b670046006400f802100aa13ac0318b950252049c39581f905ce26042bc4023824e2e5439587af0cbe01340938b950e561ebc5b38995025214040a780cf02a2020c077845711a2008c3d380c9023200ac0938b950e561ebc067808305c22d9c4ca81290a0209fc493821d01c603745ca82e116ce265422b845111a2147442385290416125c1198a5101861f940738053067e1f341f2838e81bb0c9c4c081b281930fb41f2896300e60db42bc80c480472e541708023067e086c06480c30a3a13ac593835f1089013607b8329010600dc4ca8a5b172a1cac13f812f172a011c5b3868d0a02115c468843f0f4e082c5cc80f300520ce4176804d0d2e03740b08911074104be5ca850112fd03de01581fd1056020a031c0a90eee0c444c088d30af2018a079c3ed07ca17ac06a80df011e1b4c1ea40ef972a0b8409485731099038e5ca82e1044a088c3d480c311a20cfc1f685ea819f2e642708534818f2e642708117019e1d72055cb990aa6164a03ac07511e101de49b821e80c32e542af8ecd1d723c744b0861f0791017e52f85cb101d00260048411015e0dfa004c00916ce02c45ce400980122e6a02bc585042613ac0f28596801302c40e38b9102b201845ca8b9d0012215405787dd172617cc44f80711b963724125817b025e14ec0a983e08013071c5c8859900c200245cc858100ee015c0ac807104e207546e58dc903b61d54057826b00be2e4c123829513ee07c202fcb99022e2e740ac8271013a057c22b84eb00bd002603b8b9d00c22e540048241164e14a453b879306a2011203bcb9d0012262c1b4804480af071c5c88599001207ac5ce805713160da4022405783d2079c02b8b9915a204e2030c0b10012018403b815901562acc5cc40ab973a2c9c2aa83ea80ef00240588a271739018603080b1173901860e38b910b320564038800904e226bc4e280251726077403084eb164e01545cc802106e201dc0714061804a2e4c057806103ba01c413881d51b9637240ed8269052a031a030c1c7172200240558a27004a2e4c0ee807104e21d543b380ef061e09a426a88a31732237446c89d1094a29d4030814900421562077c025172615d44d789c50f65038e2c98346818f12943d040ab949228dc057837e80e723fc065866e80c30764142815900e237245c9812f04c605e4071826480af07ac0dc8b9c80130d44004402f973a049c1dd84608013071c5c88045001229d46e58dc90a76227c2068527172900260e38b91173601146e48755042200240198181005e056422a84ca805f01cc22985af09f613dc4084009805e10445cd8083138a26bc191838d0a920a1413880af138a26bc19181d501be015c07185d70a121d7c07980f7001100be20881c71722020c038859904e202ac5cd81590452018407780b10372020c13880c7024e02bc183826b14ea00ba055cb9912e602ac0f483151735031e11480b10ffa2e4a017c033005e031c46e86e481df01841aa8b9c80c30ee4041807104e207546e58dc903b603bc0f5854317360a1421c841900c103be117822900e209c46e58dc903b606e411a84a501de08bc11487fc81df03bc4878245025e153c0bc816f04b20992077c229045e06e403881c7172209c411a84a51b9637240ed853b173603bc022406190420e34065806103b10996041827104c6106445c426384e2372c6e481db051a2b7a12cc0e300ae0a3418440ef850a05640418271015e1a4c53a88a3051a135c52d864b01de0f5211ac229045e1ff45c941b983ca07740dc8530845f020c03881c7172216641388b9912e602ac0f48315173508a61b08045132a) (ReplayFast.packedGroup 6 0x10845ca847504fe02c4014801300621d343a785b301062b4c1bb89f7147e08841ae8543090a0c8c424403197222e542f9889f0d1a10342ef81430fca244c2df85fa805f056c01840158052004c04784110f32020c03180830052004c04780550d1a004c047801f172202c409e81ef106a150c24381f90002005401785430162007c5c8868d0026010c1d38b92805f231c29781e5005e2e4a02acb9d16ce015422b809d1726128c4684055973a1e64074808303da104400f8b91113e1a340148013011e01545c984a300ce2f8426d805b00b21d343a785b312fe03d42148b9513ee11d41bb8ad3044218ec4ed80ed03fa15243e94067803e2e440418013005201545c9808f09461aec02c81590995018e06d8063027a07bc41a81f9002a29fc2148b9480c728f40148b9d06ee10a45ca405b810601c4349888b051901665ce868d16ce007c5c883db0fca004c0a181e5159200a42088055172601645cc879907ba023c11d84590ede1dfc379868b0e4e085c32380010f6213ac2ce86b905da15d44f486090c65016627088f90d7601c44324055973a2d9c44f868d0fba009431585311732138426540438fba00be32781608053004c0a28a2b145228b4510808f003e2e4444f80290c56068c4cd80430d92149c2c38411172a050423a83af00a62342014c01f1722004c04781450346227c5148a2d14420da44c5899b132a1f941d087270822020c2f6803f04fe24ec360869f131e210c24283f3017a07f2009c01f1722004c5ce80290fca00bc51084dd069900be0098b9d00521f9c3f2802f0f9a004c5ce80290fa21f745c981e504fe12fc00f8b91150a2e54214835105bd00be0148013173a1f443ee8b9303ca09fc25f801f17222a145ca80550052004c5ce80a517321f4404187dd1726079413f84bf08221f9c3f2801f17222a145ca889f0d1a2d9c52d84dd0d7a1b0c1d086470096014c00084f7005e0c1c0fc86f90eee08ec25b848505da07f41e780d104a20e4202ac42906a20b7a014c01f17222a145ca8013173a00a429380428053007c0098b9d17222a145ca80590d1a227c5b3862b00c614a42758575003e2e445428b950852015444f868d00262e745b3828b156613dc40282eb1732138c0148b290106279c02d841a80c72a145ca8b9d16ce2b944bd4059973a2d9c2988ab31731015600f8b91150a2e540098b9d16ce2e4c01284f7085220142718a210a620fd45cc845709c20d9c267404f822e23ea009c1a300aa2b0c02780b10025015600f8b91150a01545ca404f803e2e440278a85172a015622882f6809f2e4c0ad8553110101360ad80ad0f1d007e00f81a2808f037c36980d4804710440a68053150d007e011801f1726154c49c404396ce227c18f89568077087425681090646106c0fc809f0721007e015804301061044023868d006e006c00f803b030a19941a882810196150c49f82cd106a02c43ee8025004609fc0a7889b05e2016402b8199173216242cf856708a215944f0870d0e6a2abc0e4819102c5011e021802b0106104401d818507820f142a181ed04fe053c19181110122293403581b50a4613cc0b5403b808610443ee802516ce0d440268059173214c45108047009a226c346804308221f74012802316ce0d440a784e9007a0b1c540806f037e00ec040806304060c8c03a8b95087a17bc0fc86f905f1011e510801f11361a340338a21003e0d440218411009a016444d868d0106013c2808429008e02f41e1808f06b2257432d404780860d44208804d00b2013c03684290a0201540098a2914321f740128b6700c616240238075026e24bc49882cd12da01fc43c8432808f10a450c8411010624fc0b481fd059a011c175834080cf2e54214806d04f2011c4ae8323011e194a031c0591732020c3ee8025029e062447881a1127e199402b405984fe053c08b84e1059219d40cb404f80aa284c5148a19009a010c208808300460d440a78059003e010c1e48f1d1e163b342af8eb9009a368c0ae802b1be209ec16080551c620e8c30d817713362d9c3ee899d109e09f43b289cb056a1cbc7bf82ef173236dc0098a2914321044012814f038e01d447881371f22115c27c85910b120e940e982cd14f606f47d083c30c5e1cb415b82d5055618b448a829f0f7a174c3358d37009d016649f8169071a0b34065866500ae16241d283bd11ee1aac334810903f20284373405784fe053c25e88e480ab28a45108a19009a226c34680430fba00940118b6706a2059402a88f113010156057814b0822020c3ee802504fe053c49f8169071a0b3406586650e7a162403b83a512ca1dfc47b8a110e1a167a026c68d0086104404187dd004a008c5b3835104fe0bc4057852702ca2e545cc85311336267450c80a70d621d043bf88b30efa172c1d28075059a05a2021cb670d1a010c04387c71729010e01587dd004a2d9c4c580430a622e6408b859709d6027422b8351003e09fc0a7834700fa015c0d2806700b22e5421485d6808711440d288cf1729008e5b38351015a010c0a6804b0f361a3401180b1009a20b450986a10d5d0136015827f1726013403140238d1a05343cd804b0e562e54019827f029e01540568043040a2d9c1a88111022e2e640118093004a1f7403c88f1010606aa011c1110e562e54056804306a2008c1018201034a)))) (q (q (ReplayFast.packedGroup 6 0x5367c08b99065a0e6c12a80dc82972e4c0128345151a036a0a2ce0511dd033e5c9889b019d04be347867905390486718813e81cb039440d41039e3a0f4c397407d80fa04ba023c6f9080a011c12f40f596022e62077c9ab137a165a075c9ad1382165a070c53f1731023e5ca84090ce2095a03dc57313f501c63d380428023230431381448017052c5cd800b17320384357849309c200342c986b90995002e005805901c200ac5c8874310ea227c05e898f031a05d4125400b9b46052c006827f010603845cd814b082200ac5c88b9500161dbc24281210d1e2b2c1ad83dd09b1002e5cd80e102961abc468805900562e445ca897f09f617cc44f814d024e0c1c26c861910460f74000868f0d7a054c047815b172a01640a580e117361abc468897f09de13d40a68127060e13641ee802b172217cc199861905da199c15c82cd001601ec0158b910e9a1bfc03f85bd0021002e7bf8071113e208c34786bd011e20a416e800101ea3ae47668e311b6a348c15786cb1a6e040c4e5896109f6157c00583a30c363cfc48581510066381c0e680610ba60b5c56e8b951216052c5cd80e10d5e049c18384d907ba34dc0158b9100e2227c2f981ed1a463cfc7188db5006615c4190842301d62304284814901dd056e0a085b50d020c6411085730e950546015805b06f905360158b91113e17cc4bf84fb08221d845c9802500b61c3c133835109b20f8c1ee890b120e0df2090c6af04fe020c2088037024103d6070814b0d5e2e6c0158b91172a1f0c09b80a9060e136454f85f311a209b4326897e81df2e540a58b9b06a2003c79f80590abe23447c8870904ae13c420482990b6d00465cd800f0056003439488d10d1e25fc27d801081c301640a6807b01ea01e403b814b08221d845ca802b17220d4433c85f302b62b340b0815b09f62e6c02c876100562e440a580ef15862e540db8351001e05440a6841112ca235449b80e111a21e9c105883302be1b220b0c16107ba101a0b0c02b1722227c43b84c50d821c1434e86d1106e1fea0afc8df0755056e02c802b1722052c5ca841106a205440a6815b12ca1bb4203415b80562e4444f85f300f621dc3b0815b0d3a130c382818b0ff5056e0158b91113e0d44208867910520f74203415182962e54483802b172217c45cd841100b21d842f9889f01de19e43a68351038613641ee86c106fa1a7c3518b93024e1be45cd8ac3172a092c2c484e9074a0b3407b414d9736052c02c876100562e445cc84e101de2b0c49084cb08960de207ac02b1722016407a40f395ba03ca0a5c0131735052650482fb172505167c08b991f220efc08f41439e160f24104413f9726381c35940e78056039c5c8413d86b604fa09cc8eb0bfe38c400489a0826f09fc0848856825f09141094123850609cc54a411980c215c416b8118823f18bc08f41198c5e046208fc6dd01b9026656e80990ba63c2c0438ecc823715c408cc6f701b9036e45d8a6101b5037606e8059056d035601280d480a31c2c02840d787be035a081c135041902260448b9a80ab01545ce40f984621a1a07bc363110d03d603886fb173903ce2bf857081df01c44dd40ed84ea19fa074c19d040d039e0388a6881c705c435440df9b6a2e4416c842a81bb0b54155805880cf019c5ce405f80be2e7200ac015173900960128b9c81b7048c5ce40d583762e72068c1cb1739033e0d38b9c819b190c5ce40c98cb22e72063ca9d173903163c28b9c818709845ce40bd86162e7205aca5f173902ce5258b9c816311fc5ce40ab91fe2e72053c613173902964078b9c81431fd45ce409f8ce62e7204ec4451739024e1cb8b9c8123264c5ce40818fce2e7203fca77173901ee5948b9c80f32d845ce407796ca2e7203acc4f173901ce3f28b9c80972e4c324804b0b81016602c8b9a80df2e4c44d864f0b8101b601b894480b3004c1ae822700b1019e15881c480c7110c37c405b88762e4202cc01306ba003c480800d09b21a3c24383dd12fe0b3c27d801306ba003c38f8b93172222645ca85f30d7a193c02c85f30e3e2e4c08280fd04a5016636481410ad21eda029c20f0dfa120437c40119722227c151400f801e004430c404b82da206a019c1c5123607ea018c5f30c861a02017c6e70c1500a61d08b9c803f0d8c15f4015964e02ca009c05300261e9c27b897e8027014c02c801500622e74041827f00a62d9c00f8b91113e1a340148013011e056c019878f005e012c20880470e161b0432983dd05d60c8c1da893b0ad501665598b98802b00c45ce80830026023c00f8b91082200540f281430fba1f9403d8b9308b2049c0fc800100b20e8200ac27f00622e745b380290a6200945c98127060e005202cc5c90e4d014e0298b9500622e745b3802914fe1e9c22a827f0d5e0c1c00a4053803e2e445ca85f314ba227c346840d08ea00c45ce8029002601640e7827f00a603fc031822115a60dcc1bb86af05da28fc0418351090a016c1f9801480c7007c5c8889f0d1a01645ca840d1021014e00f8b91113e1a345ca840d00b2204402c801f17222e542f98a5d113e1a3423a8031173a2d9c01481870e9a1b2448980010b7210d40d78a3f013a2e4c093855303f2014a02dc6510c9e106c5c9405989f625fa02ac7e5155500c601881a2808713ec4bf403188a2007c5c8889f0d1a) (q (ReplayFast.packedGroup 6 0x2afc2e58175033a0d442088b93113605ec012844300d6083c05281c503f605c4025864f0c2229f43ad881b137226fc1c5813b03fe101c2dd83dd12920df2035c19d0c31018e7bf80b505ae07140fd864f103608e4317840701ba0f74316837d122a17cc4608b911b6e031a008cb9b00ba06740088b990886018a032cb93173605ec0ce8025020a040407e8001012a2e640318101172605ec012810501fa025402e801080c72b1408782c280bb06745c9819f172a298402e8017172603ec07f820f03062e64031817e80bb019402e88f314d901965308179172619540bd8025151a226c0e2893d00961cca00bcb93033a0284347836f172600940bd80a10d121a14073806b00b202747028d230b1e038c7188eb9074637c413d80830d1e06742088b9b1e7e2e54766855f0c3601940588863172236dc56183df13620f241a883131396005c4b080990ba61884043809d1726020c050868502f6019443186b108222e541a884410e8e1edc344802501de00543a2801112d60172043cf0b071a1ef41cf84ff053e095c17f814d02c205547bf4065972a2e4c012817b01421a2434280e700d60164037809d01061a3c2088b9b0506019406c876f0efe05f407580ef002a115c1d28b99002211b43b68115065e14d439c82110956052a035c55111e206145cc406586a2020c208838d1726028434780e7010606742088059050603640328f0b0ede22547668e051a46163c0718e311d720e8c5ca855f0c3601bc6f8889b1e7e05ec2018389019634dc12e81fd010a0454526806b13963dfc0a382b5028a04b40a185d305ae021a04ecb93010604bc05040878f7a13fc4608161073e095a037cb9b1c62381470e819f001637c403780d50e3a23ac7c88b9302f6033c1e48f1d1c0a0164691858f01c638c45cd819f001637c444d819d1a6e02144e582f50732027478581771e7e01bc1658f7f05ae2e647668e1d06021cbc4608161122a095c21780e901ba02343168641010e030206ac41d010f13e445f406f9c6238145c9817b019e067c0058df11136067469b808513963b3475c8961172a157c1e48f1d00b2348c2c780e305ea0e6404e8f0b02ee00942e18f3f1f2201bc38c8b911b6e005c2e9818c80df2e4c0bd80cf033e002c041819d06a21044012806f172a172c0fd84410f6e3e441e48f1d1c6238146f8889b1a6e02144e5809d1e160ad4397858f01c60bd41cc81771e7e230417f855f0b82192470e8011023a0c5c47587ef0e3a18bc04380a78a8a037204ecb93173605ec067819f172a02742e580251136170c095806f002205d404a8185014e1bf405a8b910e4a10fc57d4011833e2e645808010813b2e6c0ce800d0a1616da043cb01083901765c9817b004a2984546865511c6035202ccb93113605ec02e8b9b0cf238c47028427172200ac6f88d37010a272c3d3805880bb2e4c5cd889b01662b0c33c817b084e2e4427c84c880b32e4c44d86791736067c5ca87df1c62381469b83e701c625441cc817b084e2e440158083033a0d4420883c91be236dc31b871d0312054c02e8403106612ec0d08b990aa2016404388eb01c21412042c3e704f61d9404286371a4636dc33c8426810f3b3475c8f1d172a157c0ce8f3f12c2026404340119e3a2e542af8ecd1c0a34dc1f380e31c623ae41d1861b001637c413d819d1e7e2e446da841d0b3202743b2871d1a46272c06b896100c203cc008417f9726067c5ca819d08220d44005808302a6017420188331732154402c8f1d0abe3b347028d3707ce038c7188eb90746186c44d8df11e7e1d1c0598d23010a272c4b0806102fe2c045cc417f972236d420e859900221c7406b80f2818f005c07940598b9601dc03c835108222e4c0bd8025018a033c32a839f03ee0f2c1c9817907160b343a289b3137a27c40c3817f00b2031a0d0cabf0b962e4c44d817b004a1754059849d0e1a1d6c381864f160206142d686b0833f01a40cec0131735066e127867e832f1be44e681e51251046e31782b50235021e39780110286021c38a40398e7200e20b5cf0b01d2220c27f847d0a9a05aa0cacadd02dd054e02c8152829701640a540cf80b2033a077c05901dd03ae02c80ea80cf0164033404980b201245ce405f80b2017a018c05900622e7204bc059012d015602c8054812b016404a401580b20052012c0590049047602c811c81b7016406d419180b21c220c6c0590491035602c80d481a30164068418b80b214c20c4c05913fd060e02c8182819b0164066418780b2205a064c0590191031602c80c48187016406140bd80b202f205ac059016902ce02c80b28163016405840ab80b202aa053c059014d029602c80a481430164050409f80b2027a0c2c059123905f602c84ec813b016404e402980b200a2049c0590125024602c809082f701641a2408180b202020bcc059117501fe02c807e82eb0164462417180b2169203cc05900f101de02c807680eb016403a407380b201ca0b7c563028505ae17f816a82db11e411c85e682d7275c31a851b01b905a62e8855882cb37c438e81390cd6386c70e89c50ece20ba079cecd172a3ae42af85d301e5015e330805682c711f40b0c32d085e139406e415f9b6e18dc6d1815e810b0f9c13d8765152602ec042415f972236dc0e3848282b71a3c1a44153854a1ed20a8c1371589) (ReplayFast.packedGroup 6 0x36d43178b01014d001e001867d172622645ca819d02f6001c327836907a2136200bcb9311320014001817b004a2a0c36487190192055c00b8a710d561a6404940178d361ab443540078be60f34327869d0d8d001600280f5172100165cc854100222e6408b827f00062e4c5cd84e11132067421f8005172a17cc001867917262e6c0ce817b158615dc350858d0e921362002c0bf005a16445cc843f09c20d441ba811306260c8c246848f0f3a0f42001c011000636d47028d23005637c46d18905045600147188d37025900160ce8005002e0c4a002cb930022000c6da8b9b09f2001c00c8ecd172a00147188da302ba348c29b87db1362272c70280e305ea185c0a7802b1be236dc44c819d1e7e05ec012868f02b61e9c0258d37089a16447bf84e91d7201842e982d7003600bc7c88118809303c412b402f8a8e19044018ab6802f000c6da8b9b002e1e9c373401787ba000c00380191c6200446d1815d1a4614dc3ed89b113963b344f58b95000a381407182f50c2e2e4c6da802b1be236dc44c819d1e7e05ec012855f16023dfc7c88d370be6143400b8f1d064a0b5c0248eb90232174c2b885470c822304401857b005d01260ce87b4802f033400b404191a21b9a017c08d011e058200cc0f51b69001e0ce8068800b0014766819d00d100160018db5005637c471880111b46057469185370fb626c44e58e05172627ac07680051c6200446d1815d0a6e1f6c4d889cb13d6001c00880031b6a38c46d1815d0a6e1f6c4d889cb0d5e27ac054855f15ba174c75c87d4800f1f0c0b34005972a012456c8eb90ba62b7405b86390e762bac04640039c6200446d1815d1a4614dc3ed89b113962e4c0bd80251c0a0abc0178df100b2018c3478d37113600645ca8ecd009627ac2ab800301da01740e380408007348c0178df1173600446d182af00b2018c3478003000a00640038f1d1c62057429b87db1362272c76689eb1c0a038c17a861700ae03e4192810b0285015e691802f1be22e6c0088da3055e0164031868f033a2e4c00180050032001c7028d37113605ec0128b950096155c79f80571d9a2e545c9819d113634dc008827f1b463cfc7188e05135e044425e805d1722220c2f9857111820bfc7c88191011e063c19a81d100e2173a02bc10311820bfc02b8e050022368c157819d1a6e37c45c9889b0d1e05ec0128b950096155c76680591e7e38c403281c700ba220c0478aa680cb2e4c0ce889b0d1e05ec0128b9500963b3469b80111b460abc02c8f3f1c6238140208883011e04dc562850a80af3e440c8404197220abc6f8855702d20172003ce050022368c1578d371726226c0bd8025172a012c2ab8e3102ba14dc3ed89b113963b344f580e305ea185c13f819d1e7e157454683490bd2245c5c885050296071c25e808d0ade220c33f8007032a3e440b54019833a0d443c04005833a018c69b83510d1e38c40088da302ba348c29b87db1362272c70280e305ea0abc01780590c2e2e6c6f88f3f09c213a47bf8eb90ea6001405c81811a8e37242fa805d0a96066c0b782d70f02006a002c0111b46348c157802f00b22e6c031835117961a3c13f8df10082015c71880111b46057429b87db1362272c2748eb90ea613847bf8b93113634dc70280e305ea185c157819d1e7e05ec0128019172a3b342af804b0ba6065456e855705ae01945c9889b02f60094025865514c22a341a4878b01ca07fc0028b9080cb15c44608161011e023402e8803038e15645c8405781a6020a020ce310022368c0ae85370fb626c44e584e91d721d4c5f084e1033a34dc5c983510d1e381407182f50c2e09fc1578f3f1b9206644d0810900ba1be42a5819b02de1e047bf82d71d722e54204860d09fe23040b0828f011e0d245c8401b9d722e4c44d819d1e7e05ec0128b950812012c30684ff11820584047847d0aba2a3478585e901b500660ce878080072e4c0ce8063113634dc1a88bcb015a02a43478e310022368c0ae8d230a6e1f6c4d889cb1c0a038c17a82af005e016430b8b9b04fe37c479f8019003600744e280370e76268450586290082004401b8b9311360d4413f8065172a000c270811709fa01b40eb8b91158617cc2e685ce80073dfc5cc824d0032000c5c9819d11361a3c79f817b004a2e54766867f0096220c2a3814b032a15c416b88c106ca03743168f9112290106785808304b6121406981430082019c7bf82d700ae2f842748eb90c3a152c26c84ff07ba23043618161011219540474057833a015c5c884d907ba2b2c3c08b9480cf09fc270813080cb06743c04063882206741bf405d811a02ec0a440599be200446d185371c62107c0e3866a805f002c0ce8068802f2e4c033834880232e4c5cd819f172a06741a88411004a0dfc20387a7002203140ad83a9075a04ac4268b90802338145c98b9b033e002c6f8819d06a2104469b837f0f4e00bc38e889b02f638c404289cb002e0164691858f01c60bd41e480111e163c745ca855f0016067479f8e311f220474475810d107215bc11380de802f2e6c0ce850b001a16da008c19d17360044285800d0b6d004600880651c0a0164691858f01c638c45c9817b00ba067c0058df1113606741a884111a6e02144e582f507323b345ca8f1d002e01dc03c806f1e7e3ae403085cb03ee25847c8806311b2))) (q (ReplayFast.packedGroup 6 0x4e0ce801308aa114c1bc401389f225fa001c43f0006004c231802f000600640098021003a2e443a1857303ea0b8c223849909f604ac43f40198006004c2a9843f0032007a009c02f0006154c0098b91003609fc08b84e10be6227c0118027005a00dc0268ac30d7213f42c985c50b9e15cc2ec40238006001400d85530ae610fc00c80f705d211dc005800304fe045c03e84a903f900560028001004a003c04880148037004c5c8874300262e4421f84e10996000c002843f0aa61ae407b846f05d2000c44f807a8033000c0938ad0802f00140ba80008027000c2a984f9087e015c00985ae800b002c0118b9880030674000841106fd00065cd8005002e0064017800314c217cc3408001024e1be200cc003173602b405489391721005e0018b9b000a005c3a18b91015a02a449c4017805600bc020800b00063c2c0578e311a6e0f9c13d8005003617741e48f1d02ee15cc1a88b9b0f4e1d944e5868f015a02a4041841104fe008c09386f9128e000417480170be6227c00480550e9e00cc014813f0b360df402883dd024a08b400c401780560104001800b1736049c37c80231e1602bc7188d3707ce09ec002801b0bba0f2478e81770eca272c0af8032800b000c002889f002e2e6c3778b90802f000c5cd81270df100160018b9b000a049c37c400580062e6c00280090dde2e42002c02b0082000c0578d3707ce09ec1608e3117363c2c4e6801702f62e640b989cb0bc200c437c80051e3a0f240bb8033027e1bbc3054033807600440158f7f05ae2e6c785823f0ae223040b0850b009100c600181271735005e00580c3010604f40cb4005939a00140178003001629844e680730102079434780af0126030c056808308222e6c56586a1019a1edc09987a7024e1214256803f0df20c1c42182dd03f900160058db7172202b40548023038e3dfc3ea803b002200bc0158041000634dc1f3827b058205ec0b980af1c62272c2f08f0b0c6e04fc11f814305ae381c03980811d72157c06885d31b462994002400f804a05ec0c5400d833a00343a1889f001e030c3da400f833a000c46b889f001a142c3a180b30106154c0938034801b0674017841306a2227c2f98083026e09fc097803d0a16011a004c19d001a00242858150801300ac69b800d1b4600240188f0b00661654017803b0016000c008819d00560104018800d00463dfc78580331e3a157c69b83e704f60b046d181350eca3ae430a861b079205dc16b8351001e154c02788c102c2049c12b81f9008a005c078804302410026025800300820f9c13d81350eca272c5128e310012197c4748ada8067002c01d802f002200ac02580410006157c69b83e704f60b040068da3026a1d9475c86150c3600cc01880231efe2e6444f85f31e1601dc03c8a6102da09bc7c88e0700b21c7415a814305ae18bc06e862d122a230427f80f111d6016c09c4033833a29b2006c19d14da0674017803306a2227c2f9804f00ea048c00681b109b2024c1ee86b700722b2a006c041007600bc0158011006200cc0068f7f17320f2478e8f911a6e0f9c13d805d0c161d94160804f1e1601dc03c8eb90abe185430d817705ae014c0578e31013e272c218811a80a70674208837e806700bc2f9889f006229842e5802f033a020c2088351001a003c5cc80cd0066083c03f8219104602ac029839080bb000c027889f0cbe02cc35785330005013e0208003033a00bc005802b0022217471887431b46057413d8031024e34dc00d8765139617747c885f300463dfc5cc8859188e1d3c3a684111e1601dc03c835109b210b41ee80010a1600cc56582b504720462018c02f009e17cc44f800710b206740178003024e15cc2a98351001e0de426c80f707ba00c41bd86b707d100360ce800306a22a5c3944007833a000c017800b024e09fc44f8411010629b41a883790e52003426c80f705d2114c05e83dd070a01ec5658a4d024a001a02dce31131a197c6da4039833a002c00183510106104c2b9850b076e2b140838039000d01664e58e3102b2026a02bc4f9042a0fc2027c00b1732008a021c19d005e000c2f9889900020d8c22984d912fe010c1ee871b0ad20df440384dc809710dc00140419be2002e015800a807700ac766402f972a00ae0ce80688047013c001401b8c6e04d46db87431b450066121803a802f067414783788027000c094857305d203dc23284a08023067479f400d86a60af44434007800607f439c808a800b3c2c3de854d02c5000e5cd8003002602bc208837e800706740348b9b000606b40064003833a1044008800d172200145ca8b931736000c34783510f4e2b2c02180070706280435a805a801b104400281c3172900165c98003000a2e6c5c8819d113619e42088011001a008c020401187ba0d442034005802209fc5ca8b93000a2e6c001819d02f6009444c8017082600f409b80070cf217cc00c8b930022000c00b8b9b026e001c33c84e9113209fc0ce815303262b141a8800109b21b241ee81410f4e134a00cc18b07fe0da40008083008d005e0038ecd1c0a00446d1815d01c638c475c83a3172a157c30d80030be200145c9800b1be209ec0ce8f3f02f6009400b8105019a025478e8f0b079205dc69b84b9026a26c438e89cb12c20ad42b888c105fe3e440c685d311d60594401898d0a8e) (q (ReplayFast.packedGroup 3 0x8c0b0811f00223e8400087b9000900060008641000900060168411010600dc703802502f6005c00a801901de000200cc01903e617241d2802e806f36d402180411a46263401b8da2808301044d0404380820302007c00f000900ae020813e802300ac008808e807f000402f802e807b00ac0304017802e025a01dc0410da900e601d85d2806f00bc000844f000900d602082ac806700ec4b0403180821d92016c04b011900a60ce837e804f004416b402380222302010c03b0c35007e2af802e803b242c017401b80022364002401994f20012003c02f000200140098b910be603345308681000d00360098b910019) (ReplayFast.packedGroup 2 0x1736000471880af00521042000c00d1d7200040098d370c162e440048003005605ec0078015007e00744918d230016028a000c0391f22000c7bf8007001a004c6da803b006a34dc30580311d72185400f8021139600f401380331722006c0048add0ae2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000200008000000800000000400008008a004000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000200008000000800000000400008008a004000020200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000200008000000800000000400008008a004000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 74, 85, 87, 91, 103, 122, 159, 187, 205, 230, 234] 0x4400000200008000000800000000400008008a004000020200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
