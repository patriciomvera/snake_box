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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2e188830a874b13e427d879487472e4c5a1880c874304a424a439784e601dc06c4395878e0f0c15541b5836a2e421c5cb5f164a2b145b9438590660dca1bfcb9d162a317c588437b810609cc06c437392d6259415743718ba625ac499436f888214c21b6c9f513f20aba185c30b054d0dae2b38569102508f65c9823d17ba08e21adc95f17290d3e1af835b054d0d3603c80d4868b405481242d385a639f21a1c2d31cf50d061698e78867f0b4c73b433d85a639d2161c2c31b250cee1618d9086730b0c6c743378586363219ac2c31b1504b60968d84866304b46c1432f825a3602196c12d1afd0cae0968d7c859f0b3c6b34329859e359218ec2cf1ac50c661678d60862b0b3c6af43138016355a187c2ef1a110c261778d06860f0bbc682430585de340a180c13119cd0b861708cd685ff0b8466a42e585ca3322178c2e5198d0b5665c82f105aa32aa17ec2f1194d0bee5c788e685f32e3c39042f797161762168cb8905a10bd659686310ff50b9e5c8879f18561e7216fc68d16ce21b216ec367054d0b6636d86dd17510b4e73880011ce506c60d88b90811f195c0478b92859f356c15a8d5c825b35e46bd812b82561c6c0968b92825704ac5c842c79ad22f546b542c39b0e0ae46c441339a92351c5e78d228017002c69b8d4480170bd409982ef1a160b6c67e82e719da0b8466e82cf058e0b4c16c82dd0586002c811902118d9002e0058c7a85870b0c64442dd85ba324a16cc2d919410b4e1698cb0858f0b1c66042cf85be333a099c2ef05b604c417082e51a3e34846878d0919f233ec6788ce919ae332417b82d5059e32a46558ca5193204cc64b42f799721ae465a42f585de0b6c0988d331a6a348c1798d1b1a1233ec6738cdf178a3382179cd231a1a2f3468742f185e232541588c9685e30b3c64c42ef99fe0adc68042db82620b9c675413185de0bc416d82d5059e32ec65e8cb5195232ac6528c990262325a178c2e519950bbe1708cd885cf0b9c17282df19990b9e1708cda85cb330c0018cc485c333441598cd285bf0b1c16d8cbe858f0b4c1638cae85a70b641698c9e85b30b7416c8c9085bb0b7416f9021203e31aa16fc00b18f10b761618c8685b70b1c16a8cac858f0b4c1638c9c85a70b641698c8e85b30b6416d901f203a31a216dc00b18ed0b661618c8485ab0b1c1678c9a858f0b4c1638c8c85a70b4c16a901d2036319a16ac00b18e90b4e1618c82859f0b1c64582cf05a6406480b8c6285a7002c63842cf858631fa163c2c7059e406c80c8c64859f002c63942c799020b0e5c68c7c80172e2463740098012308400542c18012307c00542bf8012307400542bd8012306c00542bb80123044005400780122fc40054005800a2ee400342b9800a2edc00342b7800a2ed40034003800a2ecc003400180022ec400142b580022ebc00142b380022eb400142b180022eac00142af971e2e2c5d242ab971a2e245d142a997162e3c5d042a797122e345cf42a580162e1c00442a380162e1400442a180162e0c004429f80162e04004429d80162dfc004429b80162dec004428780162de4004427d96e2002a13dcb6f001509e65b6800a84ef2d54005426f95b2002a132ca7100150986537800a84ab240c003425191fa001a127c8f9000d093647b8006849723d4003424391e6001a120c8f1000d08fe4608002846b22f400142319176000a117c8b9000508b645b8002845722c40054229915e002a113c8ab0015089639e800684431cec003421f8e72001a108c737000d083639a8006840f1ccc00342018e62001a0e5c72f000d07263968006837b1cac00341bb8dea000a0d7c6f3000506b6377800283571bb400141a78dd6000a0d2c671000d068e3378006834319a4003419f8cce001a0cec665000d062e331800682fb198400341718c36000a0b1c6190005055e3058006829b182400341458c0e001a0a1c605000d05063008006827f17fc003413d8bfa001a09dc5fb000d04e62fc8006826f16f400141358b72000a099c5b7000504c62da8002825f001c2d980048243001c2d88004821b001c2d780048203001c2d6800481ff001c2d5800481fb001c2d4800481f7000c2d3800081f3000c2d2800081ef000c2d1800081eb000c2d0800081a3000c2cf8000819b000c2ce80008197165400440c98b260022063c58f001103162c680088187160c00440bd8afe0022052c57b0011028e288800881431434004409f8a16002204ec43b0011026e21c8008813310dc0044097886a002204ac3010009024e17d800481230be4002408b85ee0012043c2f5000901be177800480db0ac4000406b85560022034c2a90011019e152800880c7051400240618286001202fc1410009017609f800480b704f400240598276001202bc1390009015609b800480a704d4002405182660012027c0fb000101360518004808f02840024045813e0012021c09d0009010604d8004807702640024039812e001201ac095000900c60498004805f0244002402d80c20012015c05f000900a602e8004804f016c002402580ae0012011c053000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x186615e8ae08c2f2a645cc42bf857e2d7230ac9591729162e160858a8c270adc33a42f982560be2308c0030c19183e15d8a728c17258c5ca460992c22e52303c95d172911f623e8b988c0b0ad4081460385721cfa300c2b300e106de0db8b9086070014181447b88f62e62240c481173111fe23f8b988907120c5cc41478572051a289c2bd0a2506ce0d98b9080cb000c03244d189a22e6a2ffc2b50df108de11b8b92847308e45c942ad800e0ab211dc23b172517f654d8b988bf72a745cc45f9953e2e622f1c2c116e5177e5888b9c8bbb2c545ce400980122dda2edcb0d1739176654a8b988b8b2c5c5ce45c396262e722e0cb0f173914a62948b9c8b2f0acc30e44b38012165a256c4ad09662e9a18ecb9310360fa2183cb99157e147427e42e5863a0c1c6a88d53026634dc69d8d2705ca02c668680b11a1d0c1e69b83068b7f218c62388668b7b37243d58dca8b770d441ca839287bb0f745cc45b9972a297448489608b6f112c15345b58012165a2d9c2b1121617c42e245b189a22e6a2c7c58f196d0c1e1838d3e884310847f445af88423f9a2bec57d19c515be2b78cf28b5b05540ad82dc8b571e5c5c845a9816607a42b445a784322f5c10e43479dc60d1c772456985660d7c2b445a59c36208470e45a39736138427d843f09a1168679689fb1e5d167e70d88271c39167601f89348b371ee40ec82af000a0aaa2ccce57114639522cace291c56386c70e8e0f17de381a2c9cee312da3b922c8c08f011a15764068b928883227c430434b8d1a2182189c12909390c261b9855d055d06e60dc8b9086032c9458f8ba885e718ac312841101a90bbe1a8840285b713445fe41fd972619541d141fb83fa07ec15342cf8caa1af2163c44117390b0e15885c482632e6425283e0825b0f141e08ba6816f3b8c1a58ee480170b1c2c882c3025a0b846bb82cf06120c04005813105b60bbc6ab8d5905e60c4c6868d47016e337a189cce719f60c4c6878d490d6233c2189cd0919ee341c68e8d2f1a6e3502180c3011a2e0c4c0998d2a86130c4c09983091a5e350c0058d588b2305746d042c79b6636c42c882c71b4516461708d7306620cec194c15d1b3d0b861948591060e350c17083091a6116466aa83071a6e34fa183c2e11a5a34ac17982e585aa344a170c2d50602346216ac3070b22164c17082e50b1e0b522c9c57d19c916462b78cf48b1f163c65985f71969163e5ca858f196a17d4659458f972232d40258cb28b1b398c0038e648b0f3a740028e9e8b0b161418d8eac8b0b2e544868eac8b073d6c2188f5c8b0316045cc8fbb15823ee22c0cfb909c63eea210c4211fca14747f14421973210822bfd0050582401a187d00d0012403a184c3011a3a0c3c2b782db19f10c06184857f0afa0c022bfc56f19ed15f666f808519c105766ca8d9702ba2e6a2bdce9105da3a3a119c233172515e65cc843f075115de08f81bf037115c670d825f1c3915be677808f19e115ae76e8ef11de63b8c7728ed718063b322b4c07b00e1158e51e84088abf28f42ea890f125d157646989368ab329145208ba88a8b207440d83728a8329ac477453b9726192435f81a3102514e67cf84b11f41055e5c887990392055c1574537833e069435f45338a5a20d41f2452f83b62e9a0e4cb9109be07243cc452d906e20ec1b9452b9722229438c84de8a472e4445284df07fe1c5c32482ae86c72e745868c5b16290b761b182dc8a4314745cc451f8a562e720decb91037a081c3cb451d965615145ce41ad973a2e6453b8b11035a2a6228cc6c10316145e36682ae83c3077c0f082a68a2b053c288c111037e065a123c549048e0862287c1e100e114365cc84e1089211f2253c4a709520aaa130c261045209f45d4450b814e02ac153450989b6139c5d3450392ee25f4157418b8d82062c35e450180aa018c24d44fd952e2e62278c08301a9138e2718b9a89cb044c1f044df8f2a2e4226ccb990952044c24144d5893e2f6c24c43cd933a0f32267c87b099d134e44d87dd10cd133e3a18679113e1002266c8cd119e2e642a88388845b24f41168932899720b45d444c99b9e379225fce1b0492387225eca5d146512863248812892730a436344918e8621aa1fac3f517250ff659d83fc890b1d1c23bc6fd0df111ae4ba846a88e33f3415e8fce88db3cb41e48f2e88d71b44539446796762d041f244639622313c58b44619e0e3c6222fcf6705763da2223cfef088d117646c8b9888b3205c5c94407880e3fe2223c4071fed10c65328431172911062978beb0a4d10f63618c270d890b3616688dd173110ee53285f307fd10e633b861c886f150c2954435871a2fdc1c74433855e0dcc48388c5126510b63d287a9175110967cf84ab1f4110867f185531fc910364b18c2b12c110264978c571259101e7f982bf1fe910163f387e505510fb64cc83ec88032194627886a87ff1af461b86be87fb2d045d443f98fc61f8415443f5835a069c40b43ed932e0aa21f4cb93102e313440743e78346083415743e592ce25a45d443e391c625621f0c48117ee120a1efcb9512b6315c4ac43dd91b22c9c54b43db89362fec24e43d58ec21db417343cd93360aa21dfc7dd17390ec615f8584875f232c49743ad972a0abc1b988e112c10ea65cc847d090a017425382aa86232e4409484f90361) (ReplayFast.packedGroup 6 0x18b2403c225040218b23ffc6c718661b023fcc8d9028724bc0a189368fef1b2c32586c28feb2e740f587f18a8614a22aac6510b2d14862aa85208fdf21d424847e9815202b415347d790ea1e544364239846e2f6411c47d585521e6c16141f983f207dc3914291852206e23e9cb930c5a188438b864906e51f362b285750bb51f2604786bc8f8f21d43a1886c8f8700dc07580d68f83064c5e981988f6f0b241e183908f67023c35e44d99732154421a84e109b20e5238ec37310521c72076c0ef01da2e9a3d5c75102b221823d4c861188a219a3cfc1ef03da1c8a3cec5c905851e6e3a7874d05511e660aa82a68f2f2e4456687a90c691856149826a82af1854303824302ad1e563a4874705511e2e2e582c28887111422182a68f1300cc14c477982121dbe09286048ecf02a439b455386ce02a42a947658bf6094427e4763919a0002395c0af0e551d8613980af03ba09aa3abc457087e11445cc8b290b8116de0f481e70e4514762a1851d0b8113c622485b6853309fc278429185220a645d3473f8e6a1cbc03f84348e7b224c43884008e7710d439a81968e73226c5c9473784fe01dc06a4735837e070c1ca473382960544430428b84ea0a2c4334731831e2f7c0c8472f837e070c155472d81060e22395c29304ea052c1354553811a143e03b850e8a3b14742a98b988e5309fc393c10903211c9634285968e470c7c19082a68e43308c01f8a3f01aa020a38fca7514ee0aa238ec3e510460dca38dca7511c60002388cf3708d91c3e3a1887510d11c363a7869310c10e2e51d82c111060e2a385c0dd1786035a384c573024e125237cc0e50def01fc06c46f59e1a3c8a336cf0d1e3d19ae7748efe860b0c1476946699d7a3b4a2c6cebd1db116162c685848ccf388471a46259c4238ea2f0c3351c1516be6fa8e0a8b3737d4708432b865637920aec15d1b8115ee6d38dc0867b05746dd432f9b4e36ea182c57b060a0cbc19e8e868af715ec75f43058b1e0c143368e4c8b1f16043358e368b0311ac3348e2288d70cd43338e0c866b0cd42c78df6866b0cac2c08de686570c5419a8dd0862b05741958dbc82bb0c540ae8da88577290c15d846a80e30acc053807903e601c22c4c7b103a2166a2bfc74f113e1a2443044399332189415987d70ca210e2242c2b514ee1f94242457d94d61782238cb6b0e4503ce2c480f285ab0b542d742fd85aa34ec17e857f1a9d0c5616a83150afa34f2210c4710841160e2c184208de73e747d646f19f363eb2377cf9d1f551bb67cd8faa8dd73df47c746e99efa3e32373cf4b06851b967958f3c8dbb3ca479e46db9e563cea35dcf291e751ae67838f1a8d6f3b7c77a46b39dc23bd2353cedf1ded1a5e7708ef68d2b0cfc76442d39c820b4a33fce4305a519de70c8e2c8ceb385c71646739c3238ba338cded1c01002e0058ddc8cdf002c6ed45af9a760c5216ac5af05aa34522d7cd111a510c3e7fe830e86773fec18743319ffa4002194cffb20010b861708dc485ff0b846e1400b85c2002c6e342e585fe36aa170c5af06520cec19882e505c235d22d7c2ff1b5d166617f8dac861f3ffc18744079fe2101a210cfdf0841161e7ed85ae88e33edc23845839f6a11c22b7cfb30add0d0e7ac834286833d5c1a0445f9eaa117c2c18f6088bf117c7b6433f9d1a0cfa19cce8b06710cde74483368b0b3a14197457b867a16142c38e830af63a4a2c3c5871d4116162c28eae85a7394c169432d9ca20cb218cce4f063116367258304867b19b419e858d1c92166472c458d8b1a399a336ce330cd7387c334ce090ccf37cc2c7cde30b03373419acdb9065705746d243159a9a0bf20aec57f02ba0cd41958d6d1a960c520aec15d1b3115fe69c857d9a223492178cca505e10d1665182f0861f0d14187857f20150c3e1879012868b0d142be857f201115f6187901088e311c47e585811f8111c62388fd48adf15bc7e485811f7d15be2388fd286870d0c2c18f648687117c7b843418682160c7b1434188be3dba19fc33f068215ec74d43418b0e3aa219fc5851d6d0ce619c833f0af63a6219fc5871d4d0ce62c28eb4866f0cdc19c857b1d2d0ce62c38ea4866f1614759432f865e0cdc2bd8e94866f161c751432f8b0a3ac2169c2d3065e1664730432f8b1a39ba196c343065a166472f432d8b1a39b218cc3410632166472e43198b1a39aa182c33f060a166472d43058b1a39a217fc2ff06720b946b8832e85ff05746ce42fd85fa0cdc19683191add0bf60ae8d9a85e30c142b7857d05fe0bc417e858e8ccb3f0c27d8fc48cc729dc37f87d50bfd18365ca8373055e24d4120835a8247000c3dc82d90bce1832081c2b502c2048c081462384e2045c10d461d8566188c30e4661856601dc038465f913e0d2a32ec431142e100a32dc2b5088a042c081465996ce0d2a23bc2b508ed195e159808d00e1143e159850e89cb2e6425484e48c870aec5008a72845f0acc03c835700e1057e15a815f024a040a116c22f0459190615984388c7f2e745948a75161d18f63d881d11a92351c36c80e50b350b6e16d8b9a8c770ee45fd83ba8c7300c402383b68c6f064c5e8819487c30f845cc440d881a2e5231ac799172118ce3cf8b908a4f149c5ce462d902a2e4a315c811172518864098b92800f001c45a461b8f362e42000c0011185))) (q (ReplayFast.packedGroup 6 0x3d1c7cb834113e726847c449ef90f22af42f149eb89f212524f4c4f909391a4e349869105511dbe0b0876e93cf28fc51b838c93cb04642ec49e385920aaa4efc89b0ab9276e4ed8b9893b313a44ec49dd8136000c15549db8c2e30fc2fc49d9807a0642487ca75121d275608489d384fe0852487c90f0ec5204e5cc82a90e3e204a4e7c8990e19009e0168027032923e644c870e8227044c254848681af2e542c98eec8077035401d80d6912f2e4444b88f883a337246e581d103b20aaa28bc6cb0a2d01660c88059032527363608c310d89272e10a805b043127262f986c0820f041c08d8604938f025415547c7913e1f1a2fbc08d045d012e02585f717292716022803b042526ee69b81328f171a243a485ef0f150e1e4dd838692f7020c4bd8551137730141c4494f8a860e224a6cb91023e06fc0db484385720aba419c71f0ec519963418b670b7d0cf63328f990de62584419432b8cf221aa178c94d1b6a0bc4691833d172213244a3832a894b1994252894f1de63c14776884285cb25346db8b911b4623741728dbf1ba522be33288ae936f199441946e7894a1b9a22fc4a508bd16664a685988b0b22b42c24337915a0cda2c0c94d05e2160471d4339915a0ce234ac8ad0d290bfe4a682fe936b2534172415d85e225340ae42e1929a0b82182c2f1129a22b418245e1929a0bc42f0446b929a0bc423549b185e2253419e458f929a0bc42c749a785e225342c08e34934b2534178832a862b25341788314826725341788132866b253417883351c2119c600586708b0719942c144218cca10822b7c6650add1bae4a786ea8dd3253c3744341894a0d021a1c4a51e9a0d0a4d1c94f1ef126864a78f7a933f19f434082a8931f292c2f1498d824e181211dc2a705ba0ba41d94029832200a40cb416d825208ea0b5c16b02da0a9a4c4c4bf1c5120f608085e70a3120e641e8839055d261e13a81590321036e06d8bbb01b126164c889930551260604882aa92ff0d441ca843492fb386c12e8e1c92f7020c2a8838692f32e743ee8b430bb50bbe20882ee92ef104421a49759a921b4c6a348f39e1611b447949638fba134c44d8c4510c118ce5c8889f0c6525867d48f911f29257e7cf809b1f41257613f80d492b7035c5e080da92b301f4122821c883700f420d8298834315440d049579d9e2e547788ef312ab0d1c76b8eb91d81254e2038587088e252a4a8c65d01521c8a16ac89b0fb60b52337c90712160aa2005c94d0cde002c46e8db480170bfc005494f97363dcc22b8f74929b35a408c8d6a8ccb19945cd494ba0060c3a4a4c6870c9e165a017c031005e0362055c0ab04ea00cc06a49478b7a368a4a2c2eb09ee125249fc03309c224ee08b8190927305c40b186bc81372ac455782ae812f026c04b83b892571e2445c4929811e19541db4813919a13f2345c2eb08520ef21c1c6870d160aa21c0c813172505161c1838101b104f609e81450d7d03be20c80ef01b104ee361813b0d79249e5a185750779205e5c98649102d249636786d11751248e15785e90a31248636586490d85247e49a89370bae24740c846418c9e190248ecac109c7138c5cc424f9262093c497491b839616aa48cc4a707b501ce04480728daf1b5c36a8ba88763156c1d847a397221e8c38b8632908f0dcc42382ae922f125424e82e3122b0184155490597221e8c38b82e690873c0c78b8f251085240e1b982af11aa24da454c8a9126d240627d860686930d2415548ff8ace14c226bc4d7174d23f60ce81a30d7d23ee3d182ae91f31e9431a439987360e6426a41a18106233a0bec1a102fa1afa47bc12b0c5923d670d882b1c39152e2a5858a91e73c44250cf211e650bf65c983730a8a128216ac64f0ab904ce16a813305f923c623882f8868b00fc2ea80d485e30d1401f82f091df3b0476b47bd9b921ef46e548ed8c9e0aa2475c0d901aa18e401382aa91d33e7c5588fa091cf036401380d491cb01fc1e3843491bb37240e38dca87b33cb41ec8f2e91b73e147ca48d79b921ee46e548d19be237e245ec8bd1725233e08b82149193386c4178e1c918f045c24148c58c42072c2ae48c38c921afa460cb9117261c5c22c821f0b5522fe1748494917b1c5c18e400191960002283c507172122ee0f881f3054d22e60f381e9054d22de2708b9911b22b040a148b5972a181c62a835a916717a430348b19b921ec46e548af9f2210943768f971f4e20ca456ce7f059a3a02252cf4f083e3d42251c4a5094522ae46c8aa090a72d0c32a81fd03961882421c6e50e221b9c7a386e90682210a40cc81910a522a66128934914f2e5421885f30c0d09e611482791751225601b82aa911735246a3888781ca03ac15548838bfe0aa243fc2e909a90db6157836d10cb23844f84853903e2ea2428cf251e6d01ce039860082832e6c18b4139828204e435f409f813e2e9a425cb9506e60abc470860a908f23544994371957e0dc2422c7171725210e3768f7b10663e2441dcf971f4d20d60b28b909067160c2b784070b0e0ca4223833a8947128c5d3413f827e053435f482d807e1022414c81d055d209e14b8ba6904737e47074821926231444994817903a188240ac5cb0551204e40e864d0c41204653086550be61af2407c0af0822100a406c4fd042217e22e3c5c70585202e5c987171036) (q (ReplayFast.packedGroup 6 0x2942404953965e10844a948bb91761caa5abc4bf1c092d5656c82b701352d467138df10b5d2b6e0418ada969f1aac4974b4d82562b6424b4ac78ae62b1a5a5c5f30316055a312c62506312d1609584de967f2e745948a6c89db13b40c84add821e2b72239c52108e623642fc4b3d94ba272223ac47308ea0e22030c06100ba066259cc11715b92cd67668a1b1d9d2cbe7f585751fd92cae70a8594964b0dcc5ca831690db1e6c44f886c963f023c363425d84ba096415549899bbe07946f047df9726381c709898883cb1f7c0f28b92963b00b41554a07948e281a58dc9f31f2d1e660ad8798962f19a458ac6670b0901c6046835700e12c4e6a48d470dc61b845d449bb816226ea569cdfb1c1e2b4a588c45f1db52c3e2ac8936918f2e6427088c6953b045c54e4a078b9224d230ac1650c29210e1e98a071085278e01f803d12690ea65cc82ab05920ea2181c9e3072a0c0c1554b0d90ee16fa181c4a706052c2618c8e251c710d4e1a982a69603017c15543b5876630141da48ad807e24d232dc10b08f9049e093865a863322b418c4585915a1612196c8ad065919fe456867e85a722b41694305915a0c1223dcb990aa2045c23d8c1308f90bae175840c95f719ec51e8a3288872e64153810b0885210e42182aa88872e6422184a707c1240627b890083b300dc0ec81d695ef00dc3854aed8e32198a575c74d0cbd00e61de803907652ba62b285750bb92b9e13886148ad73b742b5407b822e09c445c807b04292b9633c887710d92b865cc81150952120a56fc5a11e39234671485950b4a234256ec55104292b6e2908b2904292b6625c84bb0555115e22b8b9a95af17b43404ad5972622643ec82a90e3211623dfcdc90f7e372a0e4cb910be6227c0e449739dc625cc7724ad3897e38924eecf7f1f09204625d89dc8693229440840b79dc63b9405b834895a321c443e8ba8959717ac3d386349593001415747c796ce1f443e349dd8972277202bc057093d1ba6374832e8ca3194435e474181a203dc3a086fd0e322aca563c12913d5140e77185031dc90a4e5c8829302ca0c42456ce4705063912170c8ad05c22ad46df42e185c2375a55acdc91b9636dc5f38db48f3b3bec1b48ef88d031a043ce4ab38e3e220a558c521164e0e32553c6d90dbe0aba54fc1df08aa263254ec08304fe085454dcbe9042528fe01f827f03311c864998721126d1ce6451826b03ba1ce24f3c6550275025604a8093071d244651b8a3f13ce02441c4434d854e1fa41a643a18ace0e822e3c9110b8d185e5cc861718a617ea0e2c6850d120aa20e0c1c503822e9a54cc6270b2d2a5e0b2826a889b07ec22686048c2b077430a4a95913619e43614a898cf221b2543cf331e6a168478e866c950b020c10a4a8388a61154059421b84362f1c10e49a39316268a540c2710a2929f670d82591c390e461c78bc70721299e2a7858a93472c9c2e2467791362182339c6770ce6386c70e8e131c0e2fbc70249a197322ca427e4779946e262c51946eb83d609aa2e2cb9d0b8231342e2415f821e057a374cd37016204ca1e0c14b0b521c8c0f3877885232e441e283c10e6a0a42373c6e70dd50d0e1a186ea866f0d0c374431986320cda17fc2ff1bad22b61708dd88dd72684375434193423e2a19fc3411e623d1219cc339115a0cfc765450786723b1a22fc3391d890d0622f89a2816b3d241a040b3816602d2282c505172a2b4428345b784e616dc10a483381f220ca4fbc273015e059430a495d948e299a396c5510e59229e5ce87d10c7d0cae44f832a907b03fc41e45cd8b9217344ae485390a62e4a3e7c429114d1b3e33c88930d9e1b02266c8cb09991c6e4cb871a8c531f3c3148724829305243bc490f97360c32189c56706250dee208837a8e8b266c48745cb8b961d1229ccf9f1f4214e44fb476f88aa1dba0f9c1f301660d9c32b42d585aa2e4a2bdc5990af529ce1a8868a94e32d0c2e14a6f88a611541534a6d8fa21702533c63114cd29ae2e8893494d32c9c5ce4a6791b22cdc4e84a658e3e177a52acf470681294e2f984de94a32e4444c8156949f1c6451c40b5816a0a9a526c9831739292e05780de948702bc06c4a398dfe17fa47fc1f511fd113e1398218889b113422782a6946b02cc3004a2f8dce1ba22fac315134a132446e8db48097012c2fa8b9085a30b341684a2b9e66289e4d18f4308bd28965538fa0847308e45c94a238086013410c48fb8f4e23ea50fc89b10d91f663ed87d90551258600f801d1115252e7bf8f851f321bcc2c184071296111c2c389610add28762c98b9494373b8c6018ee4942f1d0c44c8868942b17cc3034873911e21cc4334a1394ba1af2508c861187221a2507cb930c9a20bc486c621188218aa18dc31b121a2e52074c4a301c603a42534041842a010410d49e9972638142d28e0f1c49126e27c849b17f627a24abc0b30e4515ae2b589568aef15dc5c84a0b806e070c0cd4a09807a09fc0694a0586ba280e2a1853093fb1254043849c8f131044056878887472e4c32987e3074520c632985968b3f386c70e859f10622ea2202cb670552101434888608af32e642a882c90af1135e26e84d68b2b38ac2ca8e051c1d27ee47a88c9055d27de25b8ba68e8b1d142d948399c3620e470e41d784ea064a0e9c1d303ae2e9a4facf371f4e) (ReplayFast.packedGroup 6 0x1c8a612cb9b0aca28143cf4c21972217cc483866f0f3614aa25ec68d0979307e79980b497772e4444f8bba983b141c76d4c1b806e18da60cc5eb06b5305655b83fc91071e6c4414c13986a1162608c15513112d7e69b89750b1d1c9e48e8936840f081c30b432782aa2d7a185c30b064e1c9a5fcc08f07750cee3e284810ff50ca6194833a8d232d9c3488bf8981f02cc0a54c0d9d8227a64f48b88929735245538d468f5f291c4a5892f0b920aa23d6c7ad0f5e2ea221bc7f1183210da294cc190a51302e43b832a981304cc1974be79db62eae7788b5a8a4f0d94293443786ba10da0a9cbe717563894264800502a52f0601e841301a92ef66a480ed1a8d2b964db8f33177a3e9a349c7c515c9149e2b285268d231a44349879b15d92de66f88df90b362f9a54ccf271e6d07566e481d51b95269e2c68bbf16ba164c767866892a737c42358b1516ae269a4a5c67d153120465e08dc88e833e7c4088fa08d7337245b48dca86830d044a58f97084a3e9c3798952889b0054008844c819b03e40668b7880f7004c006807a8cff03ec3f0874082bf11140f3815e867319fc19c42d385a60ce234ac67f0d29101e16986948663101c1984329880e0ca2044c0890d71301e0448f1696b7022478a42ff85fe2d6a170c2e116b50cb671f832c96b337545ac4bb988222ee25f1c90917c52f0e0ef8bc288e724742394ad78e9e2b5a22ec4e9123a138422e84088f8f1a343e34ad388ae13424d1c9a3173915e600f801b0af120ce07a883293ef07744fb4885850622123c5c90b0f1516062c08b508ccf2b4c5a845858cce1612602c18b06e52fde6a48d4717ee222a4efcb930caa277a573c89b0275052e0a58ae6934f269c2c24bf991321f1443048cf9c4a18922c0cbf915a50c662c08318826f04dc154453f8a7e233a41dc6ed1075300e264859a8ccf178425f8666977717b426f44a1894202d20cac19717760652172c2e516b12d767778b5c979b19e444d8bcc980322645084bf997f238925eac08f0c750bee17682fa92bb0b8c155468b92ba1a2c1de8bd5076d10ee452843a92bb30344ae4bdb89922f6c6e546459a92351c322888a8cef071433b46298c9e18a25ffc593172d2d160448b4497f316947034bdb9b462f6a5fbc005154d2fce3e08199023213f21a5c89b06952fc61a08f9684db09b41354bef8bd227325decf97016a27ca50dcda3172236dc46e8bbc81af2d7450d80d697db3b5c5df4be991362fa25f5c8b904d52fa634780af10c12f9e5a884bf1c492f8e52e83830ef10f5e1698695172d0f3e7968f2f079e0f5c5d34bdd86a204b431d4b8f972a3b342c98b8e89db00f4276491b973a159448d40e781ce03a25edc4c9016218f46e44bd9806e06625ebc48f091a12a401c4bd5811e2f4e21d8b9497a338f41964bcf9f3e2b647d04bcd8f8a21dc43344939246145c2494bc984fe14425e3cdd316b1054e46b89fa824f054c0934bc5917226225e1c10913192f062c48dca977f3bb45ae464585722a9a30ec6450c392ef619784c89773020c2dd4bb783da07bc1534bb5807e00f449741d39e5a3cbc1e983d7079e074a457ca47115d2ece3ed8b6a971b1bb47928b8c842f085c5e88218976313246fd4baf821206625d6c4c90b5d2eae5a88e25099225f40e848439e5a3cbc1ec8842968b1ae42524b2f8c922cba58bcb170cd528367618ed6908728344214237968a08da5d2c5af16292e8e7768b5d1e212e864ee800513f52e7e6e48dcb03a20adc5b44b979e3a384c4688e3d065a117c7078e250d663b6c71c8ef10632022476086b9171f3b5c2524b519bf62d425c6c9f5136d2d4670289e91c1e2d425c5cf2114552e2671c8318938f13246fd8e0e80730ef401c89c6970f34dc4ba85e092a715bc4a9402b838600ac31b458f8b1e161241dc83b136d22be1b988ae970b17444984905972222644824b839f3e2d547d04acb95962e422f2cf131e4211b4799452d838a0aa42f782c2870b14b41c245c78bca171a5c0c3471d712dfe20a858a96fb19a43354a6d973a2cb45364b7b8fba285a5bcc3f90c811b0e53086550d852dde3f08b758e3217fa54cc7db15312dc66da8b7117212a663298a9896e710c44914b7193622dc25b6c0c116d90f4e1ec82ab1e5a0f4c7974b718992251c05849239242248a5b7c10112452db605f819096d7189c3204b698f621ee41574b5f82122a7a597c121021a145c3638c291241277670d825d1c392626084860492370d9416347f1973a0d743f848af9042174418445f5856e0aba10fc21f12350c16182866a8b0f2e541ad8c290c15111e2c38446867b2cbc1a0833d115e2772058c989016217d24a5cb2f12951e76597833c894b1e7459784a485e302c44c482f0936f2cbc4db466b8f3a19aa2c0c0b11312160235cc79d0d7111863ce846082bb02c40ae43058162262418245e1816226242f0446b8162262423549b1816226c22c7c0b11312163a4d3c0b11312269a4d2c0b11312269218ac0b1062904ce0588132899326242644335931202c419a4671931219c2005c989001637b47014407965e101a223cb2f088d2d763ce8f0296b726246f54b59931237a2044c79d1e0901d60448075146920a644d85170a67124c36143858a660e141f246af8cf2145c3574481903620a2052c10b0c09027e240809f08fa)))) (q (q (ReplayFast.packedGroup 6 0x35243708d469647068c36346c58d8a30ec35f4a89948e17542044153973a2c9c0a94a7190f62a224b9cb99157e1bf453b83dc86232e743ee8a708093059c1538049062112de5228972896312dc2588ba692e72d8459185e280bb0174109478f90f619e420042bf857e2ea20b3c16712e5096e095878f0361095e12d825705552f8e46e8bc6978b3ebc2b74a25944a3e7a5cbc28310f60352119cb930ace04a4119416d9726159c0b642cf91360b3a4b9c161054d25c63e8887510c7218c61d88688d4f3b345ca86b70d4e3b8c77289731db625c422f89fb16ff38941964ac990562b2412e4b4f948e2d3a5a2c45f17cd269e76d89a6952f1c5437d8ab293b303fc382833a934f3c7431e49a38caa188249dc89b1245229e7188b968817102c21184028f3b22e454b44fb89f62e6a06ec0dd09f22e6a348c8a303151a2e77880888bcb3ae44d382f1180e17947928a270dca1c447c28a2f14aa27cc3ce466b87f206bc0fe466792a617842d28b148c7b2e5475c85931d823bc40448b8e8a0b3b345ca8e0517263ae45ff43a591b224ba1bacc1917290cc613f89d885e32e54766859316f9044e464897d1021037606e82f102260dd42b282c7182e2e6a06ec2f102262e445c985051616264c4c88b030f362e6c27b8b950c7a2e6c2608b910a0a0bc44c9899102262c0c5cd84f7172a2e4c60b866b0f3617cc295852d130a2b5c01f8b0b17d222640e282b1074a04ac31a8375063e07ec06e411382260c345cd411382262e5427b8b9a8227044c27b8b9a82270cc4089463d972217cc29586768663305c5cd411397260bc42828b9d0cd618f47188ecd0b263ae44c98b9113221e6c4c18f1d13163cfc7eb8da3136a36d46df8e0505c2002c7d7833117362e4c1788505173a19ac4c98b9113221e6c44c8667173618f41788b9d13262e444c8879b13063c745c988990a0a17cc295852d038a1004141803f022637c410284c509820642333c5f30a5614b41d289850b9204ac01f841118221d9c391433197323e042128d370be614ac29681331f2226142e4832f1a462d641988dff0cce37ec7098673171216542038ec117a21adc76b845f1db615ac5a2466b9326308231ecb9b05e22e744c98b9113221e6c1b48b931132141431e8b9b03d2079c391463d984217cc29583a50c6a261429681c502562b5c057803f098203761388b9b02b218f431b80730cc201dc2c4808f01ba1b64363465189c2045c4c3447b948e17242044347972a3b3c1a38bec85e32e6c1788b9909c211ea178cb9b09ee0bc4612850517262e745938b430fba177c5c98b9514ea194231ecb9b02b20c7c1908bc50e4516ee13f893a8a6f2af460a44a58be6284a243c5e10c49101627081170aa2121a178cb9b080a12941788df117362e4c6128b9d09ee2e5427d8f1d164e0d440898537146e2d9c48484bc8a6f2e4444c8b95173a0c6c40784310be6055c0c5885f0d121a140a944059732138423d41538e3e1712089c46d09ee2e542c98faf17262e447668c171fae38c418684051d72054c7bf8113098902f605e821c880b2e743ee889916ce268c4e78a7714ea1012252cb9b182e2e443a884a517221d343a7875105e237c45cd8faf172630945ce87dd09ee2e5460b84fb164e044c7bf853710ba216c2e28a750e3e18745f1835117222e4c44c880f06361f3c1b985f30c9e230229bc46d173a0c3475c84f7172a164c7668fd71e3a38c40a98a3716ce242425e44a59732044a0a9cda3136a0b840058dfd0ce6101c35b8f911c0a384c6da8dbf17222e4c79f8d3702660cbc5ac8df911a2383c5e8815308be2e2476d8ec11de23b5c0448bbf094a1aec6038f9f1f4228bc79284b9155e3cdc5cf8a5509920cf42d78a270bca19ac3348b150a4727ec00189dc8227138408942f197360bc45cc84e108f50bc65cd8faf172630945ce84f71d9a2e5427d8da30c7a3dfc2dd82f104ea02bc2918a3716ce242425e42f19b462e6c61284fb09ee2e547668faf0c7a3dfc2dd835108da2e4c5ce859317223f5c4da8db51b7e26ec186832f1d722d641788dfb0d22368c4da82e11bfe38c4702800b1726169433a84071f222e4444c8f3f172e34dc7cf8fa1091e123425c8aaf0d162e7c69188a68a470d442088b9111322e54407831b08621f3c4b2896b0a8a17cc0e480830a460abc06c85370c5e192436c86128b770d442368b93173a1f745968593172222647eb874f061a3ae469b862918421e6c38f85bb106618fc2ef82ed16ce15d43458f3f1a462174453cf911c0a26d4170800b1726169433a8f1d1b6a36fc71889bb080e0cbc35b8b591bfe384c7148bd108be3b6c77880890d7613246fd866717122e5c5178ec11f3e3e8476b84bb09722efc4458c070bc23c9458a8f370cd22954335833d0bca289a31ecb9b09c2305c08984c485e31f742648dc91b962e4431e8d3718160bc22ddc8b1172618a46e588d71859044e208827f0aa2045c0418113005216ea348cb67114e1a422a6c54d16fd30b65c987dd11321e043cd883311be0abc2408bdb8c921162198cd3717b50c3e198830e98572d9c25e4c1986e63062572c3371e421bb45724651972217cc5308651069214ac0e24c259736305c6124c278c9e1af2340c5f30315194644f874d0f36071432845f18be21a024ebc2ed13ae0ef22fbc7e90bee) (q (ReplayFast.packedGroup 6 0x38542ca86950d6e3f5c5c98e0516a21694196845f1db63bc404483850b4a2c0c7eb8983172a2d9c79f8faf172223746db8da310be213c69b8b2f12ea257c2f086251f22269a1c2ce3117123b042f28b87162908165cc88d9148e0c6c18b8b95061a29ac1b4831f029e18c413f82050c62291c46c85c9140e25941c287fb0e0a1aba102c985056a1bfc39187e907ba1fec2a9891d070a2e4c48f859d0902081431b800500e61cba27ec8d9148e0c6c18b8b95061a29ac76685931d72368c4da82e100162e4446e8db71b7e2f1c6ff86731bf638542ca86950d6e3f5c0a78df116f20cb422f8edb1de202241158b931c0a0c6476085e516be121e47a88c9174222bc0e18037123a18da20acb9b16ce0c5c7668b950b260c3475c8da3136a0b840058b9111ba36dc6df8bc71bfe19cc6fd8e150b2a1a5435b821516063f5c4c18f1d06d20c7c1908c2d1efe3cfc7d78415173608ac5cd8b67062e3b345ca8593061a3ae46d189b505c2002c5c888dd1b6e36fc5e38dff0ce637ec70a85950d2a1adc10a8b031fae260c4c98af113220c7c190831b185a2e6446c8f7f029e3cfc7d78c4f17262d44196845f1db63bc40448487172223746d189b51b6e36fc5e38b5117322e24718885d109e02bc5c988d9082226ac14c803f13c614b417e87151471121e76084f9082226ac44d88171f222e3c474895f05fa22dc2ce85b108aa09fc1a644159be22de4196845f1db63bc4044822b172638142d783191d82179420a8f3f1efe09fc5c8814f015e22e4205826b051e0a5c7c88396882b38c469b875c872f3ae47608b950b263b3422f8edb1de2022413f8fd7171e14e4273841514cd0c665c888dd1b4626d46db8dbf178e2de418c422b8aa60c9c391421596ce30b46128c4f16ca2d8410a822a86332e4446e8db71b4637c42d786251a6e23d453e8bf7063108ae2ef8fd71efe2e6479f822b1a6e177c7eb8a9f02322e6c18b8ecd172a164c1868eb91b4626d4170800b172223746db8dbf178e37fc3398133143637ec70a85950d2a1adc208831b173223647bf814f1f5e2e4c7028b5116862cec1968f9109f20e5c08c8411062e2e5418f830d063623640a78a8b0422121c2618455032a1fa40e384fd06e6119c36a8c2089fb24dc4998a47007e0a62243c4f90aea23640a7848701fa0adc13f84fd16aa126c24f811f12b9121e27c8b4306a210442ba8317172a0c7c190830d063623640a788af06e624cc01f827f01060a6451f80d3069a0fbc0e18735024a18ec0188916872f3e842fc89a7123a2adc5c481950b6238c40e38455015e261c39180790bee22b42338c21124a1b841cb422b8c2e0f7448e8ab71f2209dc5cd83171d9a2e542c9830d1d72368c4da82e100162e4446e8db71b7e2f1c6ff867306a2104469b8133143637ec70a85950d2a1adc18f831b029e3cfc7d784f90b62115439187e900f2100c2188553172638145a88b43065a3c7422f8edb04fe08ac4b2896b08ce27ec2438965113619e4492892304423082243cd2301b6239c3708b831a92121c31e422b972a10443f48ecd1d72368c4da82e1172223746db8dbf178e37fc69b8133143637ec70a8595065a117c76d8b431e3a226c2c9800b0ce61a5435b88d90c4e3b345ca85931d72368c4da82e100162e4446e8db71b7e2f1c6ff86731a6e04cc50d8dfb1c2a165434a86b7065a117c76d8ef1011220045e18d230532278c52085590bee167c40c822b0b1d189e70e8bf3148e19e417a8a6b165e37c44af86270c792fce70e8ecd172a164c75c8da3136a0b840058b9111ba36dc6df8bc71bfe19cc0998a1b1bf638542ca86950d6e0cb422f8edb1de20224691829901b6278c4df85590bee1fec370858f9d8237c46a4858e9787249454a4a9f97362e4408c814f11ef154c54f87228fdb154c39145f7972223746db8da3148e29042ac8d2301b6167c37086251a92178227ec1c3006e2fca10acb9b062e2e5418f8321061a0c6c6168b9911b230946278b9115e62f0c48e84c309fa17e408c8211082217dc5c9889b0fda09fc3cf85430106205c10a47ed915e0dcc499803f0f3e046413f854301060d3410a8c110fda23da5e1cb9b1722053c3d745f7863e07e408185f68f5f2e6c27c84510b61189e5c486251c6216bc6078e04861313f42fc821106110f5e5cd84f91f222364523831b061a29ac4af8eb90b26053c7d7845714ea29dc2d8891d08f60c2438f812f0566189c2cb8723011e2f0c1e08b931c0a38c43d789fb07ad269e7668507134d29ae4b58a6a985b2e445cd814f09c22c72612cb911736053c5938b9909c22c725c7cf1d171d274e03b89d29843223c412800698332e6421f84a7118d2d5e5cd815f0e452096412871c963b2e6c21f84f909a10bc675c82f08b1f163c2f2493f8842111c19446478c8e165a3e0c7dd0bb501663e080591639152e13f893e89d713ac2a544c992d22b341ad42bf86020afa1a0cf91068111ae4dd85991b7e2f1c19784c916f237c4235831916ae1892497c68f015e10023aecb1512a623d43adca7d17ed12a63ae875b125d11fe3ca8970822b0454254847e8a9b2e745938c1889bb1374142854c93a7045c4e94c198e3e170212cc11504b2084a12dc8a304b529c644d87dd14e1305e3e4822e982b09fc5e04bff88c21aea25bc87d096d209e147882697cf) (ReplayFast.packedGroup 6 0x17fc591cb4d0c2d17de55f85f6961f0c8418f825a940b001439745278a4e2e720fdc1fb14092c360958458960324c456bcc53126928165ce852683f72b5c228831f064207ec2b28a0495af2e6427f8b93063e0c8432f4ac984e22faa32fc85f06a21a3c13a84110cf21a24342871f167e17142908083156222e44e5865e958f138458e44ff8d1e052a279c4f309fe2e9a293c451063e0c840fd8526958b197c1c64ac392da144a4dbc92b034123c64a489cb11e21c8a459cb9512d622ca175c2ed05d5246621f89188ebb2e6c18b437b815e0dea000c66f00011b967888f270dca28bc376875d136d2a7e1a880808bef17dc5cc4a9b88da3cca294c1e50fa20682078c01d00320ae455380f08a3f2e74294851e952f04ac094855c8dd709c43754a85913212422f1ca4716622af444085e294cf2e6c27c845109a115be52e856e94b31a34205491b973a114448d4a39809617cc4a64a1b973213842724a1595d60f323cec79d126d12ce21584b2834309fc0d049d9973a2614536495983ba09cc4ac411597322b845fa8114934b0484086894a834b12fc4648b92833f06940cf86c48bdb0aa42f687d4866710c419983de85ff0bfc6e482e1136a368c5f28dca861315d45a442f7807e0bda0a1c1430611096e057825a809301245c8430b97fa0c2a48fc8a9123d0fe606883f8866b269419a437581fe0dd2486c12f13b110562708414904b0a6c41244c989922e52349c3171735045608a8b988be31d3c2f84437886e2e72293c5271739116e18f8b9a889b226c349400f801e11320fbc45b03ee26322e0cb9d0bba31742e044eb921a2e4a231c46317390a2614484ea8d5f26743574a079726304c31644b7958a12da417c82f1591197620b865c93f728545ca499f8036005c0e84987804200740e846478c8e2e6a4bcc08f0475257601f80d48c8f0c8418f81e10c8d25262908b2901062752323c32707f61c8c046856889072d9c56b864681d3120c074819691070b8c24f4647879a2bea30fc61f0c8d0fe61fc8b748f831f045ce47f191f60b9a0dcc1b9004a2c02389cb9d176e1fc237dc7130df6220a286cb990aa22e64162850c927f139c533491592d6184209bc1af026d129e08b855115362ce2202c43f0556129c164840484871f4459485dc81d300a448a40e7862e2e52070c0e901ce038425342418482090c499417782f205dc06a417f830605fc06a48f1882201e447880db071a011c4c048f1882201e41c4479d984624ca12dc2730f3906c6166838e804b06e401281b08367096c5ef81b2810302041e3838c86230c445ce48d18aa20c1a45dcb9d16ce2654188c31118c225e245bc71f1739223e3e888679652177a18ccb270631214e1b4898b07211f7e04082168ebb3e9c7cb89f314aa11b479b47558a42150c2ee4753838a2732271cac309c51b5633c8b0c80af015c24a46af8fc6252219ac33517110f8e52c83e28cbf239c1ca465b807e24ca313cc1b0555189613f8a848bef1c1c4d0411d972204741ca45e59732138432d8b988b9301e406d43b585da238c1da459582321c1c0cb4291829e1eac5c8411d823a0a422c7c86f111e219a2c0c79b0cbd126626a8499172204ac441450d9732045c286456f92121de2076c0ed139913ae20e84ea8773011c01883b88ad737e43ef8e1511a115660688a968047070c0118636866b26ec2cc8dbf178e37ec19a858108d513f622a84530fd1121e37f81c489030ba42298ac6882b24741ee43d78f3630021cbcfa7070b15bc49f4319973a2d9c4c585c0842b2e440dc89fd0e5d08165c9889b10a505265cd8c2d184a313c5b28b61040a2bbc57e821502920c6440e889b0c9208ac310431984562e4a0a4cb9b0632115c5c88b9b029e2e6427c85b1123a29dc53a8317172a0c3418f8321063623640a48317172a0c3418d8b9911b21c1411585d9100e2a94555888f070905261b98933115e18a40e2889b0e3e04d420088bb02910c661158b92842b08145c88b9b16ce30b45cc8aff1fae2bf45778317061a3ae47668f7f1e7e313c6d189b505c2002c46e8db71b7e2f1c6ff86731be208ac6fc8b931c0a38542ca8e0f0d2a1a9c10a8d231376286c5bc8319065a141c7608edb0ad602241cb8c4f185a2e641028afd173608ac5c9831715de29dc53a8b9507ae071430e43d78e3e071444d86490bde2c8c310439797263e445cd83171f5e226c0a488e910a62e3a1c2c3e5161d05265c9889b14ea29dc0e2845717222e6c0a784f90b62247418b8b95063e0c84186831b11b20dcc2088933007e1d9c39181491172100409a87530e3e1d5447882d4842b115c5cd814f09f216c448e8a7714ea0c5c7668b95061a23644cf847b07ae187438f4205840a26ec50d4205842a2c0c7eb89831e3a0da45cd8b67062e2e542c9830d1d723b3418f8321063630b45cc88d91efe30945c8814f1e7e3ebc6278b6516c2368c4da82e1001623746db8dbf178e37fc3398dfb1c2a165434a86b7070a348c5238a6b040a37c45bc827f065a117c76d8ef1011208ac5c98e05090e16bc3128ec10bca2c5471880af117209ac205828f052e3e441cb4385973608ac5cd8faf16ce3cfc6168b991efe085458189831e3a105427e88d9148e0c6c18b8b95061a29ac76685931d72368c4da82e100162e4446e8db71b7e2f1c6ff86731bf6))) (q (ReplayFast.packedGroup 6 0xa062a78281081e162a2ebc4511055158e2eb8562905707ac0b642478106091a012cb91172613e4012482597360c32124c82b04922e4a0b6c35502d91ace45c86608bcf179c30844ef9686268a24fcb911b6a16f444a43a18ad62f42050c509174e13440508194862713bc27a8ba6810f2dc42d740398072127a012cb9106260e8404380248d2f1a5c3598b351db50cbe4dd832e8d93195453086c88c6321dc3188b3712191c762ba880a899725a44b3882509961c722a2c81b0a8a230a464c8f5119223461b988c3970a240a2b4c5690b3901be0378091077922566df8bc69107071461382a88df7034407b80fb0fca1bea11cc0790c0108de11c8236910313ec27c8b910e8618d2146c28d052a2e9a1f2c90918550e2e1c583e490b70fb44f688e30e4a0aa242ac327054d200e27d84f70a7a2e5230dc6351006186a426ce131c511efe5528aab17511ef65b88ba48f6f2e54766859317d91ebe6e48dcb0f6a1eec5d4405f80be2e62331c79514e10d663df83588cbb03f432e426984ce2a0c1348957024a262232fc88116c2263a32ec0ff16dd11ae6db8b911b4611aa217c7dd0bb908ce2908083071106e62178ba682db1594501405f8232279463085fc804b2e4c094802502da08cc01a81b880b7016c02f81968cb72e6c18b464d9726226c32a88c48c5f03ac06946258e0e1dfa235c8dd08d513b608b84ec875f291c1d7453d94a62e421b7c53d06dd01fe072807f01a517fe5c987dd13bd17d61a887b68b8310a45b98b94821f043c4c6434194aa289c1a183408b2b227c34684a48ae70aa433785f08ad3314c498451185da16e20a6c18b0d82053415741d784fe144444a81d68a2726744cd879489ff10fc2d841479b46060c0c4814680b3005c00d803700b22bda26fc0eb1679107620e893e89631b6436f8846893310c452e8402843b244c10e42cf94c20b3a1b7c56506dd0676316819d0ab9110e3468a5d03150fe65cd81590b450ede1db8b9a868b10441a243f5824a0f6a1f1c42917a50ede4c989910f2a21d43e883f510c62d845b28317172a0f8c3838b29076e2afc46c878b07ba2a84559843f095604ac10083db093613ec5c8889f0be61e5c5658897055e2aa41268ba914ae0f7a1fac369062e2e541f1899313221e543e88707165202bc1868abf11b21e2c1ee8aa1130a2acc21f84ab025608041ed849b09f62e4444f8a4f0be62b2c5c9857309320bb41ef865d06360edc48143e393261c7c18b878b17290ede3838875165218bc09080fd06762e4c5cd822a873719344fc89f086b31ef42fa81d084431f7450f421d87c62e52107c2e307860eda0dcc1b9023e0aaa103ca5d12122bea0b8c41112fd04f648e84fb09a1013e0b88b9c80771c7c59f400f8636083c045868f109a216c0ac868d0cf21a243428411061a0c5c18f83210a4e09d41778b950862003c391807900e2290c5c983590b462e6409e86890d0a1c7c33c868d04ea1044521800f069a00fc0458b91172a17cc34782ef08620d44107884d10b6081c10e808b172217cc346868f0cf20bbc218884d08220d4413a8a4310b6083c34486850e3e081c110890102b200ec48e82310b62114432f403b919a24cc4b2896b00760ae4027880c807700ec219421d8442103209ec71f17262e4415483f915da1c6408c82e70b5207a4047821d15aa04f4417435997222e542f981c913f608864b2803b1649081e5c882b90e2e0e541738ab10442081a027c395156100ee55388c2801f213442d808b0d0a2e445ca85f30d121a34347867905de10c42088275041e215442f8159056a004422a81c506b2233438f803b0b46042c4db83df09be08c4095800f0c7d00ee1fa84fb0b62247408484550822110c027811b15b6203457485f907360adc01d8b250cb50e6e56c839a888722e430243f589be04ac084892b0c090e6e44182aa86b32e6427085a308860adc0ab420f8d1e19e401b8411053107ee5ce89910a9905c638f8b290b81022e04584e102b22c7204ac91d0f5d022e5cc81fb02e22154347885f06b21a3434482ef0822149c38f808b15d20e6c1fa408b973207ec2938679082209d41ac868f161e098c04188e7011614845948b2711e1022e34781fb06b219e458782630116104413a8073005e1c8c22a83c0811713e404a808b1106025433c868f04ea104404188e70116083c15543f581062ac2107c11f093502565cc81fb0cf209d43468411127e1a3c04188e7161e0a3c131868902e2149c38f82ef08560d6452c84f9096212b430b81190ede1c8c2b48073074e022c02b82aa8117022c5cc81fb0cf21a3c13a868d0822020c4738b0f04c61a240b885270e3e0bbc215835914b213e442d8159012a130c22a87230ad20e741d3820f0dfe2c8c331420f81061a240b8871f082207144c288cd071a1524107854f038216544688196812b149c1ac84f907820e9c4f58057093e04ac1558663130a0252045cb9903f619e4347868d08220a6401f82750106239c587828f04c61a240b885270e3e0bbc2158317172a0c6c186835914b213fc27c8855109a216c0ac84c308aa1c8c2b4808f073a0e9c0458083173217fc08c86fd07ea189410e819504be2cc2045c1c5130a23341c6838f0a92153c0e08ba701162e6455f89db12662b64561408b95020aac256808b0a252cc62a781c08bff) (q (ReplayFast.packedGroup 6 0x1d5c01d83fb0b620acc357872305e6049425242a3972635245fb86b50e2a0c72027cb9d0fa20a8c0274243973613e421f837480c72e745b382430706115c0318b9b063613e446c8779146e16c44a1872682db2e6c0b6879e873311bc1cc4a8d951a2e4a28dc51b01060e2214dca3b05352a365c1895f03861e4440e4a879f3e3e84512895f155a1b5a40ec81d17b52a06255849a91f32ec427f89b11b4623e46db4a71930e2fda0b6cb9b08a205b2535ced714851e46025812b0f2206da374c6e91761299e60189ee94c719a47884a5f9b7e1d7252cca8b151a1e72529c7d11739293e057826a94872efc2f64a3192c20cd2516c5e1119d16be76085ae8c4b2ec460145f19bf218922d7c5af0be117f646685fc8e571cac03881f10e450e1637683848dcb3c2c3724a1f973a08cc2e18a1d933a1c7a505ca3d079a0f92483c9070c55002652f800894070a9c3cc854a93f3227c4e4470f913e1c3c6d1841c93eb0d8c0128b18870b27d41c249ef897e2c222b0cdf10f550d5e1ab8a268aaf15842ab8ba687532b841d4494f8106253a01dc03b173927b60a68df10ad5166e760859a886f2e745db843693cf09fc08b84e113cb053c50549bb815e1a3c248487990f221bc23349a990f2119a482cb670cad23d63a189048fdf247458e458d9d86163223ec7d10fdd0d5e23e88f486a70d5c1a94383964e28c451685c514ee29d41c149899136279a031c45705b613e45cd405d80c6017238dc52b175a2584408462b919a1c6a28cc1690ea22e42275c6790a3106ce31084eb036618aa4abcf9f155a3e8205bc0b71439127e20e849f1b451f7e12287de8bef36d42fb435986b22eb22f8cbab0be2243659a8ed6921714ac58a48ff82b209c413548ab8e9a2bb2447c0370555218620882988fff1b1c3ff8bf89057383c6fc841d883a2f1c5ac8ab5065d200e06a80df0cf21f9636985328fb71f1447c434581060d123d5cc03161216643bfc4bf0d211d8e208872c8ebb23745e3472591ba2eb2380cabf11550f4655c861887971cbc1e583d103811bee43d84908dd72e443a78bba8acf0d542b28bb70a61078e2b381e30a611a5e1978bac83a717cc0e946919c0a2eb22aecb9311321572338c66f0ec5195e34684d28c4b383c5bf413382662f1c5ac8ab5181117de0a88dbf16b2127c6d18c08868f13fc5d88da30b7a0d1a0d3c671034d151640e854482bb05440ae45f19de62d6a2f6cef3180d022677980888b933bc460345078a0e1a5a2d7c5071db9117e22f86968b37117c76e432d9c4e0cb22ccce2717110bfe17f8dfc8af70bfc6ff400b85fe002a170c2e11bf915661708dfe8a6b0b8400540b18162166a295c0b10b5d13fe0588dfa883b26ec2bd41ab93761662099c1330af5043608681aa881f004c2e4400181f600021e7c1c50bd90e863f0855886eb24345cd436f89fe2e6a18cc4f91005090e18c8b9c8467090c5ce41df964e08ca087c1df021d0cce1aa836e85372ccc4f742858bee2e620fdc0f903f509a6142841c846f0c345cd42158d1e2962105c88f173907e607e837483ef264c14d41f594ee1bea0f9c64f0fb61c920e9c4fb0665073e48585f0839b1d0c47d8624835723ec380877e834f19cc1d082d282a304cc2cc414d972638142d2884c82533dfc5488f80812f074c0e681cf079d023618983da804b1d744c18af9160e2c2c581898b06d22e6c09482b5004a1a3c61d89f91722195c5cd8c3b17261a3c15a8719131100960a68b9b08a20234451889b113e2e440a781f9004902360468b9b009617cc1498b9110c22794207408d856a2e6c2288565011a0ad45cd840f090210540d58c0f10c102365c8874d08821eac47f81f502a22e6c22888ff056a159427384db015e1bac29a8723051a0234211809708050546268872309f602340f9852b041608da0a6cb9311360ad45cd814d17360ad42078415034e06ac4308269131105365c8874d08821c644ab87e482532e6c228875d0aca2be45838b0b1606316c4c9899106d226140e285ef13da19bc501874f026a2e440a884f9081e243420a891d08ba2e6408c8821135229144b5880d108e0adc0a6812903ee0854415869094072e6c5018b9b0455280e5c986770bad27e65cd840f082a069c3f2414d92ca2e4c44d8649029a188453184ca93db2e6c186475d8eba2e524f2c1ab0829277e09a893293ab09d45e049b7874e12524d1cd490dc6351a47fc36511fd224620f80d883672e44451812b0365001e4488006931f020c2a181ed13a9263604189d48caf0d940fc86568fcb1f9415a898986ca1c8c3cf897f8b2219824a8c37315ae2342074c09301d111f637a8a868127024c23e493f8f36302a495c1c515cd15be5ce89831686118a112c68d16ce15ba100c201044a1162214c42905dd244e78e88f2921b13840a785b08c1713ec27b860a91eb3c2c37a8a9a8b931fa42e448f1973a215633c89628f7337246e5899f17061ee41a3c8dd1721035e1a380d7177d1f8e2ba85650bbd1e96240885489ff13e427f46878ea216c2298c54308a214c2334cbbf16ba2cd433444a5830206da152cb93114a1c640fe42a3973a2664188429f8d0e193c252429b8fc62daa003c2a505460a7c14d87a515a2001a32bc31f0e461fa403c86569187291c535482b882e25422c5cabf108d103e5cd814f14cd) (ReplayFast.packedGroup 6 0x3c741198f0b08da2f343798d230ab205345e8845f08c21aec11f8b991efe3ebc22e8fd7062e2e54766859316222eac7928f37066e0d0478e82331e162e6c18b8b950b2638c46d189b506ca1f443798559029a2f4475c8ecd16222eac792845d1fae3ebc2088351172608fc7bf8b9908da169470285350cea101c22f84610d762f347c888dd0d1a00ec38789e91d821edc31e8f9f1f4212ec25c833b09fa122c244808311d50cee5cd83650fa208cc5c9889b047e2e647c8845d1fae3c2c7d78f7f1e3a053c18b8b950b2638c46d189b50de615640a68bd11d723b345888bab1e4a11b42d28e050a6a19d4203845f08c21aec46e803b13d23b043db863d11d23e844848659179a018c59484f909a2247419d857515d2287c17e8a7b13bd0d0679f8a55068234dc4f989e910761c4447c445d97360c7c190856686772e545c98bcd11360d442088b9b09f21a341f883fb14ba1c3c2218a130d82023c3e186f9076600e417682b906e616e211fc14f09c22c72119c65706ca1f445c98bcd1736053c5638b9911b22cb4119845709fa1d5c4fa8317132226ac4d7831b172a08fc4b2896b10f2134c243833a847f16744304233829e2b1c5cc88d909f2134418b891d06362e5411986af047e26ac347893710f2134a11fcbcd1732236435789ab176a2182119c469165a1f4411985c3047e29dc38f89ab0cee04d422e46af88d21f44536863f02a629dc33b81c5026a134c43c88208caf2e6c18f83210acd00e615582e3007100ee32b87d117620cbc3f98db70d5e273c57583cd00751dbe420879b02910d965ce836517362e742288565058d1c9e5db876f054d0d661ac8b148e2b3b043db47119f3e3e8447484bb17ed0a6e5b1829a8e1f1f1444d828a8de71c3c17246e98be61e82372cb99157e1d1c3a4881286b7259446f835a8703023c1c046b5863a210a353c6e91c1d17262e4890d0bd90e167bf8b9917060e1231ecf1d1e221c4457245c19f3e3e8451288e90e82257c5578aad124a0f1c2f485c1163e18ea1cbc7050f7e17621c2c843070907f67668b95183a07f21a0ca2f1d9a2c447858f91172a3c740fe8ec11e4a3b5c79b834114aa23cc4f98bbf1f2e0bcc18e86f317060e5a2aac89b11050fd622283f4894b0ff44058db6890b383c27f8a71176111a64c9862887070b345da40d79d863b5c06b43058b260c121c0c7350c75092670e82491c3502de010801f016d0c7607e80ff0a050486090812f0a050bce00b8019016d06c6208808312ee06c2151c2ef01521c8a12acb9b029e06ca0d8c08303620a12105c68f10c107f62c98baa83672e6c031822a83071a3c473416d88ea2c7205acb9b16521f4431488d90e3e0a143f1843f163a11a424d84d502560bb424280010551018e0318b9b062d018e5ca8b930bd2018c5cd816d173a02d40d98af115fa226c3e88817061a164c75c82a31a6e11b47858faf1e7e06ac2f98db71b7e2f8c76688dd1fae012c27c8243129a060c5888bab1f223dfc7858d23035614d47028b930b4a19d42ac814d0d2a1adc23086db145e257c3e8883b0dca27cc5df8a551dae3cdc7608f251e3a08141578bf711aa26c41428bb11b46383c51641b382da2e745948b931f220a8c78581ab0a6a38142d28675172a17cc6db8dbf17c615640a6806317360c3475c86951d9a164c35b84611a6e11b47d78f3f185217bc2f4889b0fa23f5c02584f9048625345468f7f03062c445d586db145e20ec4f98a551e6e3c9478e8205168619541c081fd055e082c0d981bb11aa219422b8a750e3e071412a82f3029e13e456085b085e715543f585d88307348c0d58dbf17c615640a688dd172616947028182854702d47d78b9b00c63cfc0d58b950be636dc6df8be30ab205342f48ecd11ba2e4c44d85351c0a169433a816d173a1f447eb82a313062bc41db8f1d102e368c4af832f1762383c5bf8339061a3ae40a486a71622212471889e91f2218f41218f7e85472e6c46c80b51f5e018c79f81ab172a17cc6db8dbf17c615640a685ef0bd23b3446e8b93113614d470285a50cea05b45ce8b290fa23f5c3148f910e3e13e4121830d0ade2a347bf8eb90b260a1434a8da302920cbc4248bb1114d06de38f856e816b3ebc5cd80631e7e348c0d58b950be636dc6df8be30ab205342f785e91d9a23745c9889b0a6a38142d2867502da2e743e88fd70096013c7c88f1d09f2090c186894d151a3dfc75c85930d2a1adc2368d37016a06dc69181ab0a6a38145c985a50cea15640a68eb90d2a3b345ca85930d6e17cc6db85ef076e26146d182a30bc213fc70782f2836f3c2c23086bb145e20ec4f98a551e6e3c945d58183162102d620884f90642226c5ce8b290fa2170c3ab803b0aea0c7c2d882b30d0a193c153828b0a6604940db89fd030202d20c1cbd116fe38c470780af17620cbc4d888611b4635245fb81830d6a1e4418e42f396fe233c4d340b580fe1cba031cd2303562e542f98db71b7e2f8c2ac814d0bde17a476688dd1726226c29a8e050b4a19d40b68b9d0fa23f5c025868d16ce22ec1458f1d00c63e44785846d173613e44a68a8d1f5e08dc1218eb91efe164c34a86b708c21aec179899b133a0f343eb82a31b460cbc5d88e0f16fe2c445d58f251e6e0cdc41d89f3016a244c5df8ed71d82233c69b85e085e713e45ce8b670fa2))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c2a0804900960bec5ca838b0b7104de177835103620e742d48722823321d42288b9d0fa22d9c16f85130ead01860138b9b00c20c3475c8f3f04ea02bc6d189b50a6a022c46e805708a210fc5cc8f7f08aa115c0b28f1d08da0bbc18b872b1a6e10c45ca8ecd1726381439181330b26169444d8faf0ab219d40a686950d6e04640998bb1181216a46db85f30f9104667078b7f16221a2c35d8a2f0282226c18d8b951fae2e747bf8b99124219744af811907023c2c0318f251e6e29544f98f91107504665ca8b9d0fa22ca47eb85dd026e2cec5a088770fa2236419d8a470c62178c55b8b251786247c400811905e904de7c88f0b026d050612a81e9182d01865cd8057004e02bc0a08061172601c4537803308220a62030c05708ae2e6c2288b9d087e2e6459481410fa22d9c3ab899b133a0da4574802704ea114c22a8165062e288451484110366018445583cf079a00fc158834c80c32e5444d8275015e022c27c8165139a284c0c586f90f86023c10782ab0572047c2bb837304c616e411c82ed14de125c01980608283009c5cd8209004e2e6c4fb80271736015c2288b9d0fa22d9c3ab8457087e2e64594837f16762d0444d8317172a288414d8369015e022c22a814104c608fc2f78321141629bc37f86610c2e023c5e182011546124a11fcc170e4508264fb8b9282832e6c01380571506114c0b28ac9064104de0318b8c8207297444140b3811e0f0202bcb9b004e059427c82db026e015c5cd8481004e099c0598109020504de02b814b004d015e5cd802700ae08245c9813704aa226c057808b05de10c435e808f078104de1a88b9b004e082402b8b9302822e54045889b015e09d40b284f901da0c6c19d808305de10441e0808f073a14cc40183910d460e0a076c91d09a1015e32380271736022c199841114ba0d445c9889b015e09d410484f902ca0c5c09b82550886284c360808f0f861be402b8bfb0ada156c26883f109ce136c1dd8bdd01da0e541e5828f047d015e10782ab0572015c5928510847f14041564137847e0ccc5c9889b16ce2e6c18d8209004e13e40458165147a1134103899d1336134448e85450782023c509813707d10cce0a08b94847f009c5cd8526846718e437b420997322e6c27c837482db15b42da41618c8e0bba013c027173608aa05ac88b096a2ef201dc79b0881009e5cd830d02c23f5c0138365007602d4041870716522e4c43a8905173610441a8846d1e163c7455f816d16ca2d8418b8b950f16090c119868f0d0a0bbc38f88130362268415a839d059a1c8c3008209070d08ce7188b930b4a381469b81510a6a19d475c84071d9a2e542c986b708c21aec43a89051e7e3dfc517870716523ebc44d87d1150a10046db86e51b7e193c3ae85330ab205345e880631e4a3cdc52a89f31f2220ec0dfca2512ae0b64543416d8e0e2ca44b189710d0a1d2c372816988ea0dba0b0c3651726009c01d841106a202d4041816915fe1c1c55f81b1037e2e6c2288365004e00ec05a8083172621d44828351082205b419981610a360e6415141bf93420b344a7416992c625c434286890e9611fc38f816d119a0a1205ac2431731018e75c8b951d9a164c5a2403b86ca2e4c234802717360c5c5ca8b2d0fa21e2c01d8707076e2afc38f80b50e020f743f18169095610fc24d84d502560bb40008ab28077090c5cc40279736053c1b2803b158e3dfc5b38f3f004e11b478e8f0b061a0c5c5ca85931d9a3ae47188da3136a34dc0998559029a2f445888bab1e4a3cdc52a89f31726169470285350cea101c35b84610d7628bc44d8b991f5e2d845b28f9111ba1f4418f832100c6348c2b38fd7067a20ec5138f9f1f42289447984bb0f6e0e14606406386420c7c1a88b93113619e459785c11076159c7eb402797360d9401d8b67047e115418b8b9509fa08cc7eb8b93113638c42d28e051b4626d429a8675061a3ae4203814f158e3dfc5cc8faf1e7e2d845b28f9111ba1f4420883510636126469b84c30e4604cc2ac83811a46018c2078027156e0e5c2828bc90709009e6d189b50266156422b8b9911b22ca45c985a51c0a14d433a8eb9080e3dfc1ee8119032a009c0df834109fe14147cf8bcf0916122431c43979f3e3e84474848b09122abc31c8aa70e821924362438582662e4c5d884ff065e268c5f384a517ed0e0644d88770cf2291c3188b2f12a2052434f89c8847f2e4c5cd836500760c340a78ac7173213e4268891d06360c5c5ca833b1a46368c69b813311b22ca45b08b65047e13fc6a48d47134a0d0436f82b9037e044451f8846847f020c13f836500762d9c79f8b9b029e2b1c7bf830d062e2e542c98e31172616947028da3136a14d433a8eb9080e3b3435b8d37026615640a68bd116221a2c78e846d0d7628bc1a88411173213e4268891d06360cec190831f04663f5c44d8faf1f2227a42828ec11f3e3e8447487b7155e1724792823f10c20d34069868f07de04245538533070206621a0cb9913462f9c1cb8bf68677226c33c8631165e22ba11fc037007e0e144b5882084672e6c0a7836500762b1c5cc830d11b22e4c44d8b290fa22bfc04a8af3062e0f744068817172a0c6c18f83210232104459288af104200fc3b38726807708dc7188b930b4a38146d189b50a6a19d475c84071f222e6c46e83650fa2) (q (ReplayFast.packedGroup 6 0x29c404344ff886227321accc1f06b10d6e084821a86b30cdc16fcb1b06b60b7a181c46d1e3a290c29a8a5506862e8c18142f389fe1772090cecd183a180205bcba3016e048417983588cbf29545d1867086073c84515866885bf177416f8302861f2fc437882f50cbe0c3a338cf2114560d0c334466b8bba0b1a334cbf10de20bd4194865f858e127e2ee85e3093e236a32bc7d10da918fe52a863d9636177231cc87b11362ecc3ca886a85f7185c17d462b85fe0bea312c57b05f5185e1bf857a8c0717942bd45e78c4a27bc34885988b9f19e449d42f3816e0bcc4ee439b93060e6c1b645058dea11ac28245a190a211ac2d085e6888b173c22244bf9c0e2e4c25f83328c032e542c985da8beb3b345ca8a0d0be916e62c68a62811316e456f808881af3b3406b45f58b26290a2f6c5930a4d179e7858ba28a8311b42dc45118fb2144214ec53514a90a1e14e82870a8101d61b381e900e9111e5b3844686ff06ac1bf83a08bcb17dc0a88a5e8bc73ea45e242df9f4e0b7a2eecfa717890bd67d782f4867b1a2c19e408981120cf22edc68b0d75172604486ba8b831a2c36d45b981121b6a0d9c1b3165516d65d88b2a8b2f19a42f645838cd23c4a293cbbf1e25103e2078b9a8a270c345cd43478e36144a149c3470a4d06de0db8b9c810f1c9404341f181f60a4a093c1f1024d08fe07b823e868f05741a3457786720d922b6c1a706c915866f8896112fa1ef218ec7ad0c05015e02b831c8a231444154452f9b92372c0ea852e8abf2e744cb8a7508c5156e3d384608aaf2e743e58866872f2e7459687cb072d05760ae83a088ab115409281e7182105b614b816c8a8b3b045354541924a295c3074399973a2d9c1cc4513972236dc28945359e3a11b4428452791ba158228dc8c91611144e46e86968a231c6423b44b5973a12d42ed450588da307a18ecb83179e0c744be8b168a0316a439144ff9efe2c6a1d6ca61075910863a080fd084113be424814889ab2c8455e865e89a72e74593856e897703b423d44b9957e23342af44b598c2170a1f6cb93132e19ac1f644af86e60baa252c1b31c1d12062e8848089433c7423684a084db0a341368ba6893f10947bf446b88da2a62058cda3036637c4058846a8927296c3fb427784ee2e6a244ca731d99121e2778b9288d319e423444818d9a118223fc6cd17dd11a644d8b2e840f267410344618bd2245222ec1650a321e3a229cb9305521f6438c8a06854b0a945c9444d86a2154404085f50555111e3ee834a888b1b343d385e6854b1f8415241139be20e846fc8db51722368c1978112865b2dfc3bf832c836f2c9c0db40d781ae3c420b6c42b02d9110e38f89f48883236455f8a88887329744848482884337c43dc895f175a069458a440f8a120c4c26843b78aae14c2058c113076e299c4a380b0860b3b341828b9487972e445a58b9487773e4437843b793de044e7028e0f17262c2408987aa874306ac24f413982720aaa1cccb9d133618fa1cbcb9d1686260c2e14095972a298404a42c9859225ea181c2c7065101ce05788b9054e0b74039413985c60c0a06bc0d702710e2e08f84bb07b50e162188a5d05dd0e0e52e867b12450e0616c82ae857b2ef415e8b1286ff237444a415d91ba05721bcc3c908690dde1bb83790bca0d3a1b5c42506b50d067c28340804f009c1218b9886cb3b345ca85930d6d04de75c813686bb26fc4e188a8867f3ccc19f435b93e61bba1a0c9f31f310cf679286dc86773c9479c43338a6a19d2005c00b0ce90c2629a867285f7002c33942f59fae160a16fcfd708410b1e7eb8446856302142cb40a181422e6a0e6c87503990ab63ca876e852703e4338410d825e04320b6c4f502d90a061ad8b9484ef053c563426f862e2e6a133c81d1725098e18b8b9a84ab0044207400181f2000211fc0fb0741082647a8b90816306cc058420589ce0a02087c445021d07ee07a81fa8367107427f41b180e60a9a024c89b0cf20122026c04d12ed009e0138b9a82bb05745e3414188c21b6a09cceb90e290256459884a804f08ac0134079972a2984304404f887224fa013c317172a04e45c98027009e009c5ca8411027211440a7830d063602540d886790d12003c12a8321063e050441f843717261f145a1820500f105065ca8a611726226c32a86bf063e0c8420887c510d2050444182b5035e1c8c503881d081e206c36f83ac83630d740138a611726226c09c87c5059e262436182550d961a7c5e68847040a1fd2027c04f0bde1a241674141972a18ac21b4139862e0c6c5ca82371726226c013865514c21f1409c8679152a1fdc34f86a312a2081440d8b9d06d611441ae82c682732e545c9889b004e195453087c504aa0b3c36286850d1204e45a18b2916ca2d84102862b0e3e205c17e862111060eb445a881f0dfe0b6455b826f048617ea09cc321063e10da03ccb93172a0b3c342868f14c21954362889b0f8a205c17e83ad0c1204e436f88e30a5a036c15a80790e4502d605a84af111504de76087b71e210466346889b0f510186351869f12a1015e3dc8bac809317a436686c8804f2e6c013805700c202bc21f8b9908a22e7422a8457050a236409b843f173211445ce8457050a233446a8b290e0e185c3e8845308aa0dfc3e3811904ee228c44d88a111260c245c98b5300e2) (ReplayFast.packedGroup 6 0x285c3d4874310fa21c4233829f0be6027446588d30cee1c640568243173102b610487970c660e04568831d11f502765cc830d05d102360f68c4d01ba07ec0c8879b03ee07b462680dd03f606443cd82b30e9e1d4459385c508ae23640418da3136a164c0818f3f173622647188b431e3a3e442ba841d0ab2074c5e5868f0b7e17cc32786290d7a1b1c6f8843114ae08a40d3856b17a214dc13080b901ca1b7c1298bcf10862e847bf830b05ee15f44468885058202b4041809d072a0f141be808c815b09ec75c845f015a0c9c70288231612166c2ed8a2f0dda0bd419482c70bba2c6c52a885114861224477430b84fe0c2c20441d383da313406e81fb03221e6c59385c514ee23640418b9b16822cec60a81c50c3a074c1cc803f10c10e6618d8934863b295c32142cb9362179a08acb990aa20b2c08a8bb885d3285c44c87a90d0a17cc3a188a90cde1c64121863307aa1dac204429f83da313433f81fb038902b605687e905ba0ba4493427b84fe0c2a130c27f01a62824416425389c216ea0e9c8d918ae2c940e98bb510c1074e38b896714f22af453f84cb0639064606e81ed164e171453b8c4d03f619da06ec1031736226462680dd17d228441bb8b9909ba138408b843f04fe10441f082ef0dee038621580e081bb2e6c5cc84e1022e10fc3a8868703220b3406e88f6832309fc5cd8b9909c2045c3a881971686040c26e843f0d0e13d404b84f71d9a13b475c82431b6a06443a684251f02368c2c98f3f1c6207b478e8f911a6e04cc3018c090c4a101c35b81d3007e1024626867903ee16fc439866f04f6094a0e9cd230d162f4458885db145e1bb417a8329058e177458d8a5510a2290c477855103a62a74089425388ce22b2081cc4d1132040c34186650d422cf2081c08304fe226408180370d1a104426f80d28207094c6268b67139e1d341e68b9b120a10440818b67113200741308225189a2a7c14f871f0a3909860418b99044a05c2081c3770d1a17cc1e6857507ca0d441cb82b9121222645a08b3b0aea165459e81030cea023c130874506e62b343e783b4872f0aac1ca82e3125216521bbcb990aa2306219ac335057f009c6da42539132313432c423588ce24c20e9c74d17361d3c4c286290cde1e6c0f68c4d13b21d5c2a682351732138434384fb09ee074c2c382ef0d1e16fc2c789a8821f1bb408741ef81c20f82006c273001a1acc03b808f100507b61aa8575173614c40f781ed0e45023613f811100ba084c02a825301190a6e5cc850d140509d6208894e839b040455f81cc849b10942ee424b941a07665218b810b2d07262ed89550b91043e17a810e829b21443768a5505ea2c6c087c66b0651010e017863b0086011c06d40b5941a16e45c08ba280e3043c3f6400b80162e6c18b400b8016175c5cd400b8daa009c0058b9b172202bc44c8411016a053436a80b5001618c45cd800f08220ae43e28027172202bc13a8899172a0e5c2f98351070a272435e86f90f86023c15580710e3a083a0a6cb9907f210fc190837717221c5c5ca85f303921bac24c885d0e9a220c1ef823513b102d65cd802717221b540058717172a082415c81591132053427083f9063610445ca80af172217cc2d58351070a23940ec80b50c0d05367858b95004e2e442f9800b173223a45ce86d511563dfc5cd800f1b6a22c41048da3136a2254312857b025e1f1441285931d723e4405788991d9a169469b834918123c742da835108da0e1434a86bd0d6e023c5ff80711c0a202c4e3857516fe083c03186450a6a0cec19b8f2105be2e8c52a88ef1e7e233c21c85e0816b25b409c4071973608aa005c6d51736009c5c880af1132003c18d800b07f200865ca85f3070a30144fd400b9732009c6da86d50b4a2e6c5c880af04ea226437780711c0a2e5418d8351001e3e4469b85f3070a180c35e818b139a0534047864f06e610344fd8acf159a002c0138b910be62e7445587c5015e2d9c1cc829b087221b4081879b0faa21bc2e3803f055e1c2c126824b0dc620641fe82be80173cfc177842b063e0c8400586b314dd002e0578b9b172a0e14412831b17220dcc4fd8b9902b204f40b08b9b02b202bc5ca882508220c6c5c885f3070a0dcc48085b109b6139c4fd813d0b263b3475c8db500161a5435b8f7f173211b478e82751a461be43a086c90d022fdc01080b48d932dfc58885db06b2295442880631e16208401f886082c31a8c4684071815e2e5418d800f004e2e440b08071086217cc0c5837306421c8c53786c88ddf2e6c00786d5004e2e441a48b948dbb23bc32fcb950b262ffc03188510cbd0e5e1a4885f072d1b6e47e817d0ff51b565cd8b9304551b2617589010e111b1636989f88a0b3c2c5d1850487031b5c1c0421d843a2e52042c0850d4a257235dc69d0ff51abe32a8b4306d91a5e70289c68bc3348c2f045e38bc63e4446d46919812179a074cb9909c2045c07488c68d030e846da8b9113621a020e6c5d303991a2e2da81b3130e22c45fb4681894a251c4e34485890a22c44e346739d722e5476685930ce519d652e86808a3f2e742a181eb0a3d19ce4778f1d14860cf41ac8a550a690ec678e846d17150d6651782de86770cec1ac42578c8e2e4a05acd47177a02d4075854904ae0f141d84671936219c2242cd3702661212338cd37175a))) (q (ReplayFast.packedGroup 6 0x2bc43a1851100020bb42f9827f000e29040418351070a08cc09480d880a73c2c236808308220d44177820511ce05c410a8ac5085634dc1ca8549072214bc166805316c20af40c7815d06e20a142ac89ed17420c245e885770109014e2908b4302062e6c69b830d0b263ae418b8ecd1e7e38c40f68f91189a03ac02981d317ed03ae075818e815b1a245cd86790d1e07bc0568af1130a07d45fb803a815b15d45a181ed11322e6c34786790d123134342854d0e3e17cc13f831b000e29040418351070a036409482b7015a08ca0f7c27f063e00dc39b895b0e4606ce3cc802d175d04a61ca8b2711b215d41558405000a0b8c49486bf0dc22a9c29b880c821f1d0c0f68c4d0e3e07ec28840eb860e1ddc50b40b1806e18ba01dc8d9020610445a183511a6e0544041846d0b263cfc44c8e3103da3c747c88c4d03f615fc01d8af5132626ac4c283d70f3614444558b751a4621a45f48da31be2107418a80b1050610a407582e10ad62574766856d1d722f4420488ef0242166c0948a2f14860a74087403b989a15fc0f681fb164e17cc2e28a770aaa00ec24c408d9d721adc36e403b8be61a3c5e5827f130a22640f68c4d03f600ec04681f70c9e0ac401b862f0d8d043e0948a8b16363e84087418f88da3c740d5815d0ab20c2420386b717fe368c18a81b317a22c4418188ef066a02c2075ca1117d2106a029cc4d16762d0408a8b610afe2c845f389a30be635246a380eb12c22e6c29b82091736064459d8b41022a09fc4ba8d491a8e03ac4b08575057204444a5825103de104c198803d031e1d9c0ad805314de131448b41ef9736269415c8b2513462f9c29b8c4d16c2351c6a486df12ea22640f7803f042209f410585be842326946a48d470dbe240c18d420985562fdc17181f504220d4420283951026249c07c84310aa907be496843304fa21a42df86850f35074e626857f17ce268c2f98d491a8e03ac09782b903ea19141718537011a020c1a88395124e10c42088171072215541668a750bf102364c2808c831f13a401e818e8323268c2f98d491a8e03ac4b08b9b11322d0459d8c4d0e86050c589842d159a22043d0812b0e2e24644a58b99154625bc1e8414396c221f450b411597ce268c58987bf1546252a042c1ab1be20b8418b8ecd1d7238c40f68b431e3a3e442b58bd10cbe23bc5848df1104608ac702407f9b4608ac6048696800f2e6c081808d00fe001c5a18351062e021456689b903e60f2446c80830be62d8444c85750636045418f8321061a0c6c1c289410152037449b4115833e027417780ad12520f8c35f826507fa1b8406d40ad8be62bbc17682eb03e20dcc15681f50a5a17342aa409d8d1e0fbc5ea86bc810b26e40f98b4307920d442f98aef16c222645a08b3b0aea0c6c042843114ae0e1431d89d70d1e023c0f884c90d8e0ab413c892e810b17cc44c83df033e27ec176896706e624a438b87ad0d7a21643d0400791b22b8c0418aef16c22d0459d8c4d08222744003841101062cec150896714ae0a1c30786e304fe2824069859d0635001e13f80ad07fa001c48e8abf013a0c6c2f98899061a0c8418f80dd01520e1404286cf02fa24d412a8373127a1b840fa81f10ea5027618d827f0be622642ba830d06420c7c115809d06a20c5c2f9801101520a8c1c280850f9e05f445983df0c1a132c17682b90e2e0e544948458813b1c8c537879902121ca40cb84d1115a1ed427c89650b56186c38b880510b20452003c8d906362ed413f85f311320274265830d063e0e94352895d04c21d9c34786e10f32001c36382530c92050a08ac3810d8d03765378799027902b64b48ab70636027649b830c80ff02345b08b41167601fc5cd8b99011a040c71880dd013a090c05640dd8b2607b45a18263012d01fe3d780dd04fe259c5208dc91b961eec4588a57050e183c36b83811022234c208807f13c60c6a06ec9ff14021ae2056c8990e8636d45b08b41167617cc3c787971a462c4c69b89b0813b2e6413b83a111322d0c5cc8b410e8609dc5b08b9b08da36d42c981031e7e38c40f68f1d167615ec2da8625013a2e8405682e7085a1dcc3b88967061a208418d40ad97a22e6421f84251f023e442ba812b101225147028ecd0aee271c5848c1d024228bc37682f506520b1c2ee8b1b14aa214452188ef022a3ae204ec5eb12d6174c3d3879705b2184204bcb9904ee36d46d189b5112a156476684251f023c747c8822b1a6e38144f68c0917a2271c1bb897d1612307404b8eb90619025e4da88950c4a101c35b8f3f07b225f42ed8a2f0dda0bd419482c70bba2c6c52a8851148623bc3538b08811b02740568b9b168202345208b3b148a1ebc523841f0b26040c0f68b431e3a313469b8b9909c2045c26e843f04fe348c79f8e311f22025c28c85ad17d2100c215837700fa03640f740978356368c20e85591732090c6da832f0b6a0c245e8833909c2045c26e843f084a3e0413f84ed0b62065c75c84f709ea117c76680971622176c51786ed05ea0ca416385dd163629544288a4311de28c41bb40ad83da3134046857f0a9a07cc4df409d968202345208b3b148a2e6c44c81ed189a285c3a1887115a210b42338acd1576186404e867f03f619da04ecacd173212ac04e85f30f2d027621f849b02561ba2046cb9b11322d0459d8c4d011a) (q (ReplayFast.packedGroup 6 0x34dc0038b91004e36dc71881ed16863c747c88b41167612dc4b9898502062e6446c8f7f1be20bfc2f2856b17a23ae4588859315de0c6c4ed8371022a00ec4d880e11485040e4b1868502a503ae7858063060614d44778a5516361bc417a8329058e17743dc87110595038614988ee81372d9c08c40018a26001c6db8b91004e37c43158e3105fe34dc2f2856b17a21a3c4b18b6716860c5c2bb8ecd1e7e2bbc5788b61015211b444d8f1d189a15d475c85930f162c442ed809b16863c742c980071b6e2e440138df10c5638c417f8d370bca15ac5e8868f12c62d9c18b857708da3b3475c8b110bb61e2c79f8aef15e22d8427e80a90822226c27c81ed1f222d042ba85190e8e134418d8723024a125424e82ed01c2000415481f3138626fc2548414813721ac39e846702061e2c27e80a9082213e418f87e902ce0ad409283f509a20c6c24a809b05da00041ae80ea8207040c092872282072e6455f84fd0152104427c81ed16863e445a08575117e125424e87e902ce0bb415a84d101c20c6c410877507b903ae0f982a881c3164c7858bab0a6a29541a1809b17323dfc0f88b1b05521bc432782f50a660ca40df866a813711944bd4097800e2e4444d84f90aea21543c7845d08d22b8c5778097015213f42688723123a049424e82430ebe1d645cc85fb0902026a04bc00717222d0c6268679113621ec22e89050a2617542c98351062e3b3479f885515de2b8c57884690f1e10442368e31004e37c46db82ff1a6e17942b58bd1034e07b478e8f9109320c6c23f8321063e025c785808d01c21044041889b04fe090c01b875f1006193c37240e197422c244118e05013a154c0f0872314de041a04ec351072a11341c88b99059a162c55f880c812f175433c84410c722e643f783ae80a7107441189c71be20afc197403b90862e0c0a6401986660c242d28df105c1001e029801904fe2e6c081831f06423cfc0f68b431e3a3e442ba808308220d44075810f0246043c6918f9116863c740f68b9b02063cfc00c8c4d1132014c0758e310456368c4da8d37026615644f68bd106120ce42f983510822020c2368e05061a164c18b8ecd063e0c8418d8575007e047c05484fd07de02e43cc8d47094a027404b8b9b02062d0c1158e0500a6368c0878d231a6e0c6c186801908220d447c88f1d03da3cfc075803f023e02e46a384a5063e1fa415a84fd0b2626d40998559061238c44f68bd1062e15dc2368ecd1d722c442ed85f30aea261c53e80e10236063c5848f0b11de00ec5218af115de14d40038a55137e0d0c33481f307621f54293800116fa0bb433389eb1b69025e1ca89270c760bb4171808f13ba0aac58482b7011a3c2c0948965164a250435c87171182080404b845909f2090c55888d9041a03b42ec4129904203742c3409d87de17cc1a8831b013a1af40c58395011e0ae425783b2824721843b3834d01a613f41f7879902121ca41dc81990982245c08d8038823f17cc041827f11322d0c2ba80d9070a1ecc4fc820f0dc21be43718377055614dc15c84b0821f040c2f983510822020c00c831b1132313408780bf05de0e141f189f90d9e193c35086a30b7e21ac5b0879b08ce13344f1410f96862e6c0818019017611a47c88f1d03da3cfc02980eb061a164c6d189b51a6e04cc2ac83091c6208ac4f68bd1062e15dc2368ecd1d722c442ed8411010609fc18f8b411676037c05487e90f320ad4084825303322e647bf84d5145e043c78580630a6a295458d86f105ea0ca416385dd11d228944af83730ba2048a087c1cf148e261400340eb861a164c6d189b51a6e04cc2ac83091c6208ac4f68bd1062e15dc2368ecd1d722c442ed8411010609fc18f83210636000c4cf8037010a11a405d80df01521fa43cc81090e52094c0cc891d17323dfc0e1895f145e36d4376807f05ea0ca416385dd163629544288bab14863c2c4778a470a3502ee05d83850d8902163b3834d0366034a029cc4d113200645cd8103061a164c75c83171d9a0c6c79f8e310286064423e86fb0f5212446f88d2315c62bbc438877b0eee1df40d5846705c224cc410893106120b34785841f080e25ec23683510d6e1d941c88d3707860574291808480332e6c13f867900a60ae400c801d021e0ddc5cd85f30d1e0c3418d88990cfe07144668371157e020c2088345070a036421984b101d5043e5cd8103062e3b3418685931d7238c45a1822b1c0a06ac0298a7d0666101c13f8f3f03da3c747c885751b4610742ac89ed17a203840878db5004e13e408f85151be2130c411838b093a2c24236808300ba023478586850d121c7c239410f968607b47188b9b02063cfc18b830d0456381433c8d2300a63b342c98eb9035629f419984070d6e368c20e855913da2f4413f80e11622261c15c868f06363c747c8832f138e2c244778a43067a020c208853501b2257469b8a55068619a41d8852716fa199c6a489a317ce14dc25840eb8c92067c0be88fd0c25038600e801906ed014e33c868f1736040c13f80531732045c27080ad9732137421f808308220bbc1f080e101b1014e33c8d2303561a3c5cd8103168608ac13f830d0b263ae418b8ecd06363cfc71881ed1f222d0459d86850d121c7c02984110cf21a3c056803710c102b62ba8b4311322e6c3478679015a1a14344871f021e) (ReplayFast.packedGroup 6 0xc7c45c800f005e2ce44e48a470d9e1b445cc869f0a6e0e9200ec06f000209cc057808308222e6c1a88499003a2e4445285f307fe023c2d4800f0d9e27e405d88250d461a7c5258033006e0c6c53784d90ad21354233406f973600745c88825005f104400080af0636020c13988e712ba0d44007811e803b10441a88b9b000202bc24c827302ca1ce422a801d1b6e17cc01783ff011e16a4391402f968611b478e8f0b00022e6c69b8151001637c41708309007a0c5c4fb8e0504e602bc041841106a212640b28739003a36dc2f9806f109a15dc5ff882500c614d413b8f7f08aa07b47c888e7015600bc79f8a55063e0d640398bce805f00746db8b9b000209cc05781650e7200ba00ecb43007a3c2c5cd8001062e20940318535082202bc18d82771efe2e6446e800b04e6059439c89f71c0a13e400e8d3702a237c4170830906a21264041846d03da3c747c885e50ad6208c2bb8bff066e02342088083015e09cc70e897d034a01bc40087410bd20b7c5d08a5511ce00dc79f867b0fca037a046c8cf175a003c6048da3068a2afc04b81ed1f221974234895f05be295479f8b670972023204bcd2306f6239c06a89b1031a06246a489a50b6216dc36f84b108ae148415c809c811b081c331406f9c3a200435f83ff06f6239c36f8ba0807b00040058273015e2e6c01e81650e7227dc7028df11a6e0544170841106a21264412827711ba2e6418d806f000202bc5cd803d08220d4424c85f31736115413980af02ca1ce400786bd011e16a4391406f9b6e17942b5882316fe0cb470e8249034a302400788011b4604ec1a2858a807b002c6f88d3702a20b842088351015e12645c885f7114a17cc2b5800f04561af44008e051c3a17c2017c31f00020c8434688b907e210440578b4306360d4424c808304e615d42ca85f3011e305c11d863b14de0ad41e381070906239c1cb401d96862e6c00083171d9a11b478580af001637c40f68f1d1f2207f42c988251d7223bc5d18f21011a00740008159173500760008b4306a23e4478e81ed001637c4785846d17360c5c69b801d007a3dfc13980af0e722094208831b010615d4190831f07e2191c45c8e050d1a09ac017868d1a6e0544000800b1be20b841848083168611b413981ed1e3a3e441e383c9078603ac4738b2f00de1d0412480e080df1a3469b81510002002c6f882e1061229740f68b431e3a3e445a08b2f147a13542e7874111a20aec19d8ab70b3e025a017c3910c76040c166806f011e247416885950a66200c39082d71722158c4b280f3051e0dec47380ef005e03c415541039a6e0544170830917363c741de863b011e16545c88db709f217942d8856b091615dc7cf8bff0675023679f82ef011a0c8418f84311a6e22e40a882e106120ce42b5889b0bee17946db85f3001e115460b872281d72f3c4ee80e18676025e5ff884d0aed00f6005808317361d8c2a884790b6d00760a882e106122e647c0842506762ffc2bb856b048617da003cecd011900062c980071722009c6f88e311b6e0bfc00082e5034e15ac5e888dd1b4600745a18d371812179c283846d04863dfc5cc8f3f03da3c747c882371d72166c2ed8a2f1d722e6c6f8831704563b3470288ef175a290c29a8a55163619a437883b105ea149c19482f1058e2c542ee897d0841007611283510822001c5c88001189a226c00e8eb9007a0e44192401d800231340038b9111360d44208801d007a0e440708ee3064500760008c4d0d1a001c5c88b6711361ccc6db8da31a6e3024482801d1c6207b45a18f910aea164c48480e10e6a025c0888109072a00dc31b891d0162135451e88730d5608d204bcb910e6a0f1c78580271be236dc17f82e50ad62f4446e85e70b5e14d478e846d034e141c5ff827f010610441a880971efe0cdc0cc8197006e2f3c37683c313ba3c2c5c888dd17360bd427c820509b60ca408e82c71c0a17745d68b1b162a03aa01ec03d0d1a2d9c39987350c6e13a45cd40b1806e1044041827f10c21e24058876707e625e429940eb8b721282070cb431e1638c40038b91004e37c46db82ff00020b942b58bd111ba368c69b8c090bce16bc29a8f1d08da069c2838bff04fe0074041841106a231343468b6711361ccc04b8f7f066e07b47c8857514e63b344778ba31e42128458d86f1061e0bd419f83290cda0b1c5be85dd1f3e3e844748711155e0e0c6918952812f11d408b873a803b001c5c88243173100065cd80071722000421f84f906e900060008411012e020c00e827f11cd0076626809b1e7e2d0c78e830d0b26001c6db8b91004e37c43158e3105fe34dc2f2856b17a20004214857708da3b3475c8b110bb63dfc5178b9908220d4404b8d23010603847bf8b991c62001c5c880271be236dc17f85e50ad62f4475c8b110b26348c626809b1e7e07b45a18f1d1f222d0459d801d130e2f3c37680eb16c22b8c57782f506520b1c2ee8b1b14aa21445d58a431e1623bc46c85e713b604544d840eb973200745e78f7f0f16164c626809b1e7e07b45a18f1d1f22258c34282f506520b1c2ee8b1b14aa21445d58f0b02a625cc4c240e1872a2ac4626809b1e7e2d0c78e8593000e36dc5c880271be218ac71882ff1a6e17942b58bd10aee11b47668eb91622176c7bf8a2f173207b47c880eb17321e2c626809b1e7e)))) (q (q (ReplayFast.packedGroup 6 0xc7c45c8273015e09ac451831b06d2264c4c88071172600cc022400597220a3c002403986420c7c45c8273015e09ac4518369062e2e540128c5b1326264401c879b00e22e4c00087dd01e2217c01989850b9601042d94033856a1c64019404582220f3c020c03f04a500e64c58321063e22e413980af04d6228c5c8828f0c2a2e4c3ee8004806725fc391401f91ba2e445cd8033040a007c40880af03aa372c6e481db06a20bbc03a840b08561c8c5d3854900e5007e5cd8351007215240ac80451b9637240ed801f006602bc47f82950a9e102c136401f972623745c8801f0066011442780af10ae043c5ce8001033a1c646e587850256217c0208b9900721484041841106360c8402688dd172200cc00f810f173a2e4c18b884f10ae00040ce8dcb0f0e217c0208b9906d2203c03084311322264c079404d88c6115c53a8c110e460d3c15980610faa1734075404583ce07a439140418aa200e615b803917362e6446e8b910b7a09cc00581590a9603a422484f11172274a01cc039021e2e7405788dd1722002c6e4808300e610445cd804102b201cc041800b03ba1d8410b82230b521c8a020cb93008229d453b865b172a16dc3918177056615ca020c01f00e6213c05788570822020c0878b9d0016372400083170bbe2e541b485b70e460c7c0bc800c80730adc0e8810f173a020c2088351006100ce00f8b67021e2e7200fcb9b021e2e7400f87dd172608aa00fc8dd172216f401c801f00660564005827111ae267c057826b114601045cc8b9d02b2002c22580a5025601140938b98808b2e4c000814d0c5a14844178622808301045c985530e4501065cc8117173a05641388107029a115c29080408073007c5ce84b500022e4c115401f973a007c0008b930aa6040c391401f91ba2e442de815904e200cc5ce801f131602bc135898306d2102c18b8b9503aa22c44c3899f06c6115c01c801f06c623745c88b9d1322264c18b8a77006900e65cc81170ca20fe426e831b008a0dcc15b80e90a8e14bc21580c7019200e2022cb9909c2115c20587cf080629242d889e301920b3404f4035972a19bc2b9879b015e14b401f88608067079c0f4872280632ac404881de803b020c0058271173214342a8801d00f6280a00fc351173604a45cc88dd1722018400f800f1b9637242c4889f0cea0c5c5ca401f91ba2e4402684111736020c4cf8987072a0e3c1c681291732018400581d51b9637240ed801f173e00c4019817900da0b342a4826904e2079c10d831b008a00d431d8143172a25944f18a3d015e0512036c06f00d900c602684111736020c4cf8987072a0e342a4826904e202bc4cf8987072a075406f803101c618ec2978313018a032c259404d91ba2e44041800b0b7a09c40b38b9b01de0134193835f0e45059e5cc8b39003a07a414d8b9a809b01340878311172503be28f8083001609c40ea8dcb1b92076c07781eb0a862e6c13483b70832063a077c171009a002c1388dcb1b92076c0b3817d048e03bc0b8804d062103be07787df048a25642a7817902de06240c640ef809a05c40b3800b11ba2e44138817d048e372c6e481db0b122e6c0778060831f253c1c68091144607420c6c08304e2063420c8a4a831b09c46e58dc903b60a34527418981c600c4146823c81df09a40ac808304e202bc3b0800f11460a342498a5b0c9603bc21e417d809a05c41888b9282cf07940ee8167096905c6041800b11ba2e442de827117322ce400e81e905362e6a026c083001623745c8827106c201341b088dd17222e6c03089950a3d01365cc8b39022e129c2a881e503d6084c5c98b9d0002283c026881080c309a40ac8083001609c445880af08220c6c18b8321061a0c7c4078b95159222e421880cb001e030c297809913f20dec36580608187152410c80c3071905b64ae893282cf00045c941538a860d541c6414d8fba00042e14143884e06e2094c99f0106261c0b8406f8a160d4c0374125804e37c469b85e51046237401e412389961f4a08fc509032904762cc8b09005e14aa08dc38d11ce288c4c041159a6e19c2088c815079d043e2eb8b9a80132d945678b470011041e5ce80010f81010602080e881e303c45ce4103864e2e4a079cb910f360c6c1e540f1800210ba075cb9d164e261453240558a4215442e18a1d1731014602a8051042503865cd8316817730244d88da30cc6348a000c001172a1a4a055c0131136003204ec411070d025e005876303420b1445c408d815e002c139808306a20bbc4bb801d073a1402039c00b03ce2632037c8b9036100f669b8df10bce2c244d8802f84921d6a00ec1e715b900165cd816d09f2059400589f7015e09cc26e843f16ae2c7403b83670b4e28d4205808f0946135c1ed825f1619000600e8b9b104a00bc5a18b9b00020c5c766803d104a3ae4588800b04e602bc2ba81590e72081469b81511be20b84184841106a21264041801d03da3e444fb84f902da09dc22a88dd1c0a2e647bf88d9000a089400e40059e7e0bbc2058321063e1c8c12d807311720acc359800d051e003c04783a7006e14e43e4813b0a6617cc2f78a39174236dc38f82ab109a179400284ad0aee208c24b86730256233c1f48bad105e0f9c604844f060e368a017cb91000217cc20880af0636002c13981590e720d4424c80830642) (q (ReplayFast.packedGroup 6 0x294c0138b91172a03f408080030bd606241a88679113e053424086cd107a14645b4878308620e140fc82a3018202fc17681990ffe04141ca4011863606c45cc8b9b09c2002c03b8a53004e2e440a6851908b62e542d180b3113e17cc1a88321082219e40b7807d10ee042c5ca802717222e645cd807714a606c40a685190b46227c2f9841106a219e40b7807d10ee004405481b30545042e153810b16da0bbc0d9c49900421f3c36786c1043e06f44b4896701761aea0b7c027172201dc0b7416d948605b20d8c039173506be33385851725069e7c08b991f2210940c741419e1611b40a0414b804e052c5c8405f88f2017a0d1c89908a5007e58488cf1c62007c5d6419f913616420c8c27f03862f62009c0250a6a28bc009418f8dda063a009c6ed0025063e31e8138814f290c47783171d99004e31f8138801b004c053800c80e301c41c44135949a298409a418d814e004c359406d813619f40368b9c831303f40e6414383ce002c0a14139827201dc17a40ab814e02aa094c001025100f61bf803c82fb04cc3454179883a1212027c00b009e2e720bbc00b0b6d002644e80088063020c0188b9c82e3072430040439726010c5ce416f8016195c5ce416d8b4214d20b3c0010aad054e0058971173905360058c0a81af092c2fa40b5816a035a0a5c00b0fb5006600c84be828b229441a8738828709c41ad413986520b1c03b407580ea2e72004c009173900160028b9c809b01345ce400180022e7209ac6af173904a61cd8b9c824f0fb45ce411f89de2e7208dc487173904664838b9c822322ac5ce405f80be2e72087c1f51739041e42d8b9c820717fc5ce40f396ee2e72078c949173903be4978b9c81d325cc5ce40e7847e2e72071c78f173903565bd8b9c819b03345ce40cb8cfe2e72064c8131739031e1d18b9c818b26145ce40bd92c62e7205dc301173902ce2678b9c816310045ce40a594ea2e7204fcafd173902764c98b9c813726645ce409794ee2e72049cb29173902065b08b9c80fb2d945ce406197261924030862080ef01dc5cd407b9726226c327862080ef0c8418f856680eb0a940e24073863e1fa2038c9cb023501b63f3861e80c3068c29940598fe22e42026cb270885010e3ee80010ab900e601c8b91062e2e542ca8317172a0fec1f5831f07ee0fc4190831b00722e443468a5d113e17cc0308071086e010c038808f062e2e5418f832100722e44026808f07f60c7c1fb83210d6601b2026c43716ce0fc418d864717261f742bf8581009a1c7c039404396ce2e6427080970a5210fc27282910b022bac14587a90b62168c21c805912020874021896d027101ce41987cd076901c6327825680db1c8c15a832114de0c5c5ca8039172217cc34683fb07d60c7c18d827f01061c4c1938b6708722e4c4ae864f0faa159c53a899b020d018618b8b95044a246a01cc0391235015606f86d301a900e619080391726154c3d2404d96ce227c3868a148073009c02a8083082201843468037009a00e40a9873506a209d4048854301020b344c7810f0fba0004190827f029e226c04d806d00de06645cc891d00be078c22885650ace201c43f8aaf01ce0e0c058406180aa009c04184110072054c2a1827f072a272c3cf403980aa10443ee800116ce0d44030806d173212d4186807106a20154208806100da00e418b4071972a0c5a036c27f029e045c27082c90e7e065a01cc06d120a28a450c806100aa10440418351029e01c4026805508da3c747858ecd0b263ae40308da3136a009c6f882e1061201b471884070d6e2ffc4cd8b670fba26742c082e50ad62f4403188511efe0cdc5cc8db7088e28a450c84110002053c46e80390eaa04d47c8845709f216c448e8409049e0b3453d88531f420f0c376864505ea0ca416385dd163612845d188ef0bce34dc05d4071810202741c682cd01221cd4037891d08122ed451f86ab0ece0424391406f84fe053c28a862680db28a45108a1900c2226c34680550fba00041908b6706a2025c03680390eaa17bc22b80b3142501b6057814b0822020c3ee800104fe053c040809d071a0b34048873503ae247401a840912ca257451f893b100e017a030c68d00aa104404187dd00020c845b3835104fe026c0578317012e2e545cc84b51336267450c86630f2a27544ae82210efa1e2c2048039059a027202ac22504de2e52026c91b16ce296c3468647172601345cc88bb004e1f7444d8487021e241411380010bfe0d2c0d7878d023219344ca831b14662bec51d8885111211c417c404d8c8e2e4c3ee889b090e2d9c4ca802704fe045c270855113ca013445d8083062e14fc109831b172a149412e891109790136013827f09c2045c4f2843f00820974109807d183101065cc84e1022e024c463403980aa1d5201ac79d02d900ce0e0811e800b00145cd4025972a164c7668eb91e3a2c442ed846c800b0da44c58317172a02bc2058273004a001401c8321063e22e418d8369062e2e540578993132223fc4518033015e0ad42b983cf007e2182019c7230aa62e4c00087dd006600d201ccb910c2a2e4c01c87dd00022e44190831f04b60a3c14b8165117209cc00584ef06c6115c22a84f90e4616c403b8509017a16da01cc9730f162612002c15913160c8418f88b904e602bc13588a300722c1457a80050642) (ReplayFast.packedGroup 6 0x16f40088823007a0432083c78b00fa02041a884111726056c0008103013219541cf84cb086a0e4c0a9835d059a22a44d989bd13e205bc0dd8077020d06ce55f878b1726226c0ad80010baa038c2c58807118a1c0c327824302ce17f43ca41b180722e6a097c1d90be904864288011062e048205acf0b016a283423583570a0a04ba0d3ca43011102de6f880b7016902ee03b80ba813301dc04c406d80ee01b2027c077009d011603b804480eb01dc03a405f80ee017a004c0770011001603b8004806301dc018404380ee010a075c07701d5013603b804c800301dc000403b80ee00ea003c077000d04d603b8134834701dc334419780ee0c0a094c0770251062e03b855e831301dc26a8b9c82fb01dc25a412780ee049a08fc077023d05e603b84d282eb01dc478417380ee06da08cc077023105be03b856e821f01dc087410380ee040a079c07701e503c603b80f082db01dc231414980ee05245ce40e980ee03a2073c07701cd038e03b80e281ab01dc06a40cb80ee032a064c0770191031e03b80c6818b01dc06240bd80ee02f20b3c077116d057603b8362816701dc05940b180ee02c2052c0770149027e03b809e813b01dc04e409b80ee026a0adc077077d054e03b8a4c812f01dc04b414d80ee29a2098c0770bbd020603b808080fb01dc03e408981120502097c34302372fc4378849f027104462b08810803f37c4411801f0bce386c70e899f11ae20ba086cecd172a3ae42c988ef02d901be397806e82170d041dd85e3027103f66db85e51b4603f2082c15105c215ac426802f02b903f65c88db711ba1a42077c68f0691039646c896b0ff2292401a40dd9f022e641a0836b049a04e205dcb9300020efc3268134815b381441540999726226c08d40958d1e19e460a409381ca14ca042cf1d07a6214203fc1a3172501ae1218b98809f26ac4de85c2808b26b44e085c28043279c5cc4015972a0bc42f683b08023295437381a680072e540138b9100222e6403b8b9b0006005401085a310ea1d0c52985f3113e054c44b87970c6a26ec03e8769070a0c6c4fd815712ce02ec36d40218822056c0aa817502e60d3418f40158022000c5cd850d009e00540d88b9b00222e64001850d022e09fc27081550fd202b200ac015056e0dda00acb9503622e6c0088b9900060c6c08b827f004e2e4444f85f309c20a2420885a3032e0054054835f04aa0e14201806b02ae026421f813106261a1a00acb9b00222e64270811704fe065c5ca80271722168c0018789113e17cc39184f1002a1ec42d58327108900565cd80111732154446384e109a22e540138b910b46000c286831b009e0dcc04a89fb08620d445eb4011802209fc04180770126000c2088a53004e2e445ca874310ea2afc38381890be6227c0778c1512ba0e1408686db0636162a008cda30362104400a80a906be100c218831b04fe020c001895d04aa0acc0058e31004e36d469182fb00423ae4203832f0c2e3cfc03b8a53172a164c5c88d370be6227c0be8f9117a2011434488b70022009c5c88b9b00ee1ac403f80271722227c18d8b9b00ee294c5ca822b1726021445e8b9c810b00040b382fd0462103203fc1c5022208ac5c940118d7e023c11c850f03fe2e4c7028e1b0002044432a8179161203ac78e846d002101160138b91113e2e542f982b314a6062c4fc87b30dbe143c5c980010222202c1e782fd01fa0aba00ac0031736011402780150e4501160108b9b06360c7c3918799056a0c9c03b8b930002002c52980271722226440b8b950be63e4475c8ecd1c62000c69183a11b6a185c4f68bd11622202c2d28e050b260bec20386b7065e06c479f8d3702f22c244778a430a8201142d18f7f145e021403f82f10a4e11ac52a86690762046403a8348810b3ae47668b11172a164c4778a4317060eb40094045972a164c7668eb90b4a002c71880271b6a000c691832f172205e458488ef14860bec20386b70a8234dc2f98b9b03623cfc03b80951e3a0c0c29a8f0b14aa1b9c33483b10a4e0bc403f82af00760a047bf8045013a18a203fc00b1c62009c6da8b910202235c4a581ae809f1e2413f8083082200dc042402197360c32008cf0b000d000e03b8a53172a009c5c8801100060464027400380060c6c03b80110126002c0b7808100fa2e6c0d88f3f14a638c45ca8593004e36d45c88f1d08da34dc33c83210be6053405985f70c06368c3128c0900422b343c18f911b96144c2da8eb917a2101c03f802109f62e6c03b8a53004e2e440a68519172a144c1a8832106360044208896511aa1e740768a6f09fa0acc24c80fd0f3501fe41c810508620e144a082a30152005406e879d11b23c2c0038b090bca01fa082c0271722227c43b84eb0d821c1434e8925106e1fea07ec8df081900865cd800b00ee294c0138b910362053428c80b3113e2e5433c80030636004407e812f12ca235401087cf054604241868b6d123a1e7207ec0271722227c2f9809310ee294c07e869d0a2e1c1410f87fa81fb009c5c8889f0be60c8433c89c908620e1415180fd017e03040058a53004e2e440a685190166227c3c0810504ce042447b410597222da45d740fd8b5604ac07e80150016294c0138b91029a14640598469172604245b681e10986181207ec2af0e2e0c9c5c94003863600445cd81b100ee))) (q (q (ReplayFast.packedGroup 6 0x39449a8a79135604c2023c01302f2062c04b8046808b0eec09c80570bb901062088b9b0022008408b827f0106154406d89c5022e154413f808304261384202805b00a2131448c402f962a00bc0d7403d9be200446d1841d1c62044c46e85e680432e6c001831680230104785804500fa020403d81b1082238140108d23035600645c98b9b11363cfc0ad8e3108da0d4418b8b951d9a000c69b8df1020a020c5e8833906ca013c75c80630b262c442e080111e3a14d452a834300ea16f47c880b3000e024409587fd012a37c4718843f017e1cb4411846f007a126c6da40959efe2c6c1dd81390bba06fc2998079170609fc0c140918042348c020846d17262e6c18b81b106a210447188e0502b6000c6f8889b1a6e04145e881ab00320ce4027801100ea2e5418d80b30196164c79f8f0b1e3a3e4400387430b7a018c29a8ecd1d722c441b285c114aa0d0c3c5808300020b540ce8319055223341b8895f0dda04e42ee8b1b1efe10fc05f84750e5a208c268846f007a0f6c0d48db480f3174c2ad40759e162e542c981b11e7e3c747188e05172236dc0928f91000d00465c98b9b062e3b347188e0502b6000c6f8889b1a6e04145e8804f1d722c445ca85930042348c0d5801906720d9423680411e16018c2e080010c9a01d447188e1129601cc5c88db7002101d65c98b9b062e011403e8081172a01ec265831b0002040c53084110042020c03c840d0c162e440a78791030a05fc27e84d080e72e4c03a834880233e4475c80031be234dc76681b11e7e38c470281251362045447780b708d62954008834302360d5c1788b1504ee25f40d28f7f0e82063a027cb9b061901065cd830d0082013c5c98b9b062e2e54022807d010201ec265878b06422e4c000831f00e60ad406282a903e60d7418d407391b20534153831b056622a40b389ab02d901065cd804101660c32027cb9b061a03e45c9815b000203ec07a80eb016601065c98b9b1136195418b8b9514c201040228b931736034407b82b502e601cc0b74041808e010447185e9027e0c6c304404794c2054c5c9865502b60004326889b038a24ac030836c808b2e6c18b8b930002056c05e86890d0a052c02e8021012a381469181ab003238c475c84071be20b84041868f036210445cd8f3f172a3b342c986b7008a03544318b911b6e14641bf89ed08da0d441778bd1024a2c4405388ef0b82011c04a8b93010602f4342815b008a218c3ca8411172a0d4426687470cde1a24000804f009a22a4059896b0081011e785838d17460e7c23584a107620d0c06e810b02d23dfa022cb95172600040ad80bd0d121a140a5805d004201ec04a80830d1e10445cd8283008e0364473895d02ba0114027804d08ae10245cc80b309c61db412c83a90af2221c15b8461017501762a8875502ce2e62023c351010610441c68b93017a1a3c0a5808303621044010828301b2011c78588e7172e3b347028d23035600647188eb9080e2e542c986b700f637c444d8f3f02b6100c1c480911a6e0974155810504b201740288bd11efe051c03180ad023a05044778a2f013102565c98083012a02f204ccba308d62954085839f076101ee11b8e311c0a2e4c0ad8b9b01320c5c0018df1113606c469b810517a23b3475c8b11172a164c2368f1d0042348c0d5801906720d940608f0b17fe00043168f3f1f2201ec38c8b911b6e0494477819680f72e4c5cd815b01320c5c001808303620d44208800100f62e543c582a9099a19bc7c8846d1e3a38c47028df1113634dc0828bd101823c2c03188510356006419c836517fe3cfc52a83430b2618843248e1d0166001c1b88b0912be208c37680bf05e604e2060cb931736056c04c8317172a03043c58001113618b4095807b01660534075816701961bf40748b910e0210fc54040b397360c5c5cc8243016503065cd830c817f090c1d040419726056c0008a610c9a1954471812880432e4c44d815b0cf21bec5c880271be238c47028d37020a2f440208b931136056c07f8b9b0cf238c470286fb1722009c6f88d37020a2f4427e80208083008406080bf01522e4c44d867917360c5c5ca8b2f02b60d4419086fb1722009c041841108da38146f88d371b6e179441180e30e921464718815100320b4c0008b990aa2243c278810117322c244be80410e5e045c270819a82030404530864d0caa012409380bb12460de4432410186ca2e6c09040ff97360c5c5ca8b931736226c07185190cf2056c37d8b91063603fc27c82da81ff2e4c44d8679165e038c3a4874702b61bec5c881b301fe04041b88829119a23b2010cb93113619e45cd8317172a2cbc7188e051a6e054400c82d306ca056c37d8b91004e020c0d88351082211b46f88db70bca208c0ba830d0636100c24c847f03662e642a8810702422c240108ba0820b0544170856b020a17946918db70cf21bea090cecd1d723c745ca859303623cfc58880a7024102ce78e8b950b263b347028d3702a200647188eb9080e1adc0018df105c206c479f8b911b6a0e842de80b30ad6208c6918bd1007a2c44012810d002105be5c98317172a06c420883510006020c186831b080612645cc8551020e3c742c98ecd1c0a34dc0a880191c623ae420386b7113637c479f874701c6348c0828bd1162200940b78243173105be5c88db50742) (ReplayFast.packedGroup 6 0x2e4c2348679113600545cd830d0636056c00086c30c9a1a8c4a84027876211347bf810a802f000c0108f0b172600545cd8011029e23747668e051b4626d400c8e3103620c3475c8407172a164c35b831f064237c417080131e7e042408b87e9069e3dfc2018431004a19e469b847f026627b44118bd100c6050451780171742006e58488ef026e01142358b1514aa2eb40858c09076201046db4017802e006c037402583620c7c08487e906420d3c20182a7040a09fc5ca84db030e13040bd808301be10c444d867900aa200c4fc86c1011e012c2158661036a080c034812d0719008e22b84f90b6100865c980151736053c186831f06422e540098001029a23640138109054e0acc0148b93002a2e6c0d8831f0006004401381090fd2004c0108f7f061a0c6c5ca88d91186291c0a78ecd1c0a368c4da80191c623ae420385930d6e37c41708f3f06d2054c2018f1d1a6e11a4218842b084619e4099895f13da208c7c88bd1162200941028a2f0dda04e42ee8b1b14aa043458480fd0ae223245d086c50382247401b802b00460192014c16d08ae059c27c84ba804f2e4c0088013002a00847bf8b9b061a291c46c814f063609fc5ca815b0002064448f84f9004e004c5c9801517360c3400888d9029a062418d8b9502b6000403e84cb00522e547c88b93002a2e6c0d8830d1d723b3471880111b4626d40018df105c23814009831b11b2230c5d0884d17a22c4400c84070b261adc79f815b0002054c78e8025145e34dc01d889b0fa603f42a2402982da115c0768b4f029222643e9402782fa057404e845709760132010cb9b029e13841b74015802a01ac5c8401597360c5c0088b99022e09fc0098b931736138444c81b1087e00545ca85f3002619e45c98b9b0362056c28c815506561a8427f82a2802b2db401485b1173210fc270835107c2286c1778395091a123c49483e2802700440108db51c0a348c0138df11b462ad402980131c6234dc08e40138362004c00a82ee80272e4c00880211b6a2e6c27c802f007a3b345ca802d1c62368c4da8d23083a15644f68bd11c0a006419c8507029e009c6f88db7113206c479f815b00021a3c07784fd00c234dc1ba85b11efe13a475c802511de28bc02280471f22004a023c7410e2225f4485401588620084017803d1c6200446d189b51a4610742ac89ed17a23b3460e8b95005a381400c83390a0e2e4c6da80271be236dc44c81b11e7e056c000859304863dfc7c88d370be614ec0208f1d067a28bc0238eb9002623bc29a87410e2229544be852b0029011e5cd830c808304640394015962a0054085403d80d636d2017cb9b062d00b60168ecd062e2e6a016c02d002238c46d189b5083a15644f68bd1183a2e6c2c98a4311de3ae4186402d972a0382010ce310022368c4da8d23083a15644f68bd11726056c0008e05065e00846f8803d00821a3c69b889b009e2e547668061183a0d1c01680d7005e237402b402d9a4600846f88b9b0022368c197803d00821a3c0168047009e014478e8e31136a10742ac89ed17a23b3460e8e0500320ce4283805b02e20cf435a814080b7348c0108df1173600446d1832f007a010434781b1172600b4023804f00a2381469b889b02b600045ca8061068e3cfc02d8ecd036234dc0088da31e7e38c47028987005e283429a8a5506863e440d180150619016e0428a550686016c70280111b460cbc0d88d371be22e4c44d868f02b600045ca8061068e3b3401e8f3f1c6201d446e802f141a00541864075972606c444d868f02b600045ca80611d9a34dc0088da3065e00f479f8e311c0a015c50680150619016e7c881a280af2e441978df1068e044401740519c0a00446d1832f1a6e2e4c44d815b00022e5403083471c6226d420e855913da2f447668c1d00320ce4283827f03623cfc167864d069217a42818b91174202ec46e8515162a2fdc50685f5060a069c7c880b4809f0c5c5cd40478362010469b868f1c6200446d189b51a4610742ac89ed17a2381400c8339065e008401e8507173637c479f84e109d23dfc75c859b008e02e40c08d471b92021c017858d025e022451783170089011e0088da31a460cbc010803d173601045e5868f04fe37c4023804f1c6200446d189b5083a15644f68bd109d23ae42cd84e11efe2e4c44d8d371c0a006419c8507065e06c479f815b00020c5c5ca8ecd0b26018447781a714860d1c51780511726226c0ad800100c21954530864d069204ec04982af140a2e42028c53514aa042c00a8b15005e25f446e88111721013e0698082808f00445f080a904fe06640848722808b3ae45c9889b03623cfc0ad8001172a0bc4030858308d62954085801506ae0b3c3268f0b0bd204d2016c041179602a40088b9b04fe00dc04180d3005a01145f0819902121c8a022c19302aa1c8a020c041006e2182020ce310022368c4da841d0ab227b45e88e0500320ce41978021007a141c5cd8df103623cfc0208b991efe011c785841b1d7216bc0a08a2f1f220c5c75c81b11e7e38c4766813708d629540d18b1b008a0d5a023cf910022368c1978021007a38c44da841d0ab227b45e88b930002056c5cd804117320c5c7668c1d172a06c446c814d1efe381400c83390a0e09fc79f831b061a3ae42c988ef14861044041895d008e05347d08b8312d6)) (q (ReplayFast.packedGroup 6 0x445cc817d010201f418d800b029a236408f813108ae03b41a88013082e0032009c0111732000c186800902b2003c002800717260004005814d0262115c0768097014a0c5c5ca817d023e17cc46c831b10ba217c05784990aaa11ec161803f0531003609189368017000c007803902b2001c0028b930002002c190831f117202bc564831704e6020c2088351101e09a4061840b0856004c1a884110006002c041801117320c8418f88b9062e2e540578b9304e6051429080f100622a7c4e5888f001a1c8a009c13108ae2b4c207806900ce0dec012821a80230c7c001800b064222e40d04009862e2e5400485f317220044009831e80230c7c00180af172609cc0a28317172a00240038001000a2e640be832110be018442e88b9061a2afc2f785e906a20d1418d8847118a039c381808f0c9e03240c680f10e4500260018317172a0c840578b9304e60514002800100222e44003831f070a22e4004801117220c7c0094009973205f442f80090d7a023c1e0401380060c8412d8297051e001c01c800f015e2e4c13981450002137421f815f05ba0a9c205818d0946023c54b83da80231d0c0018039061a003c18b8b95064202bc5c98273028a0004009812b0e2e1c6400a8083063e0d441c2880f068a0c6c45c801102d6131c11783ab136d0046003853b0f1629441b980110aaa18245cc822d087e04f200ac003000e004c3c98b930e2e0c5c5ca80af04e6051418d8015002e22cc1c2401780062e4c00082af0116018200ac003062e2e5405789650c0e0e12009c0030642004c5378367031a023c0214013863e004c0018043011e0f02009c317172a000c0578b9304e6051429e87a30002056c021819d011e01641b98003061a0c5c5ca80af04e60e142d48345063618240b5813d0481003e00784f91721003e18b8b9509f217cc00984f9062e2e542f98003001e13ec0578b9304e605140008385063614ec3a181568027000c00784fb062e2e540578b9304e605140028001070a007418d853b02fa21740ab400f82b62e4a003c15b172500165cd8003000e2e541b480131356001418683211726056c00180af04e6051418d84110002045c007810917320184391818d0156023c01f8569118a0dca009c00304e60da40058083082200e419080af063e22e4061840308622e4c000840b08560514009815904d22b24007815b002a000c057836900720c8418f88b90026003c0ac8ac904d2001c5ca8b9304e6051420884030856102c0058083018610c42f98c170e46050c084806714de028200acb91051e070401984f302121c8c0c68c170f22067a009c003015e2e4c1398039028a02345cc83690822100c218831b061a001c5ca8083068a004c01c8003011a2e640578369061a2afc139800b068a001c5ca8321063e22e45c981450822100c215840b0106030c218831b0002059412d828f02b61e2c00a85210a9e209c2798017013e217c42e80610a12070426880090bd21e44423847705aa1c0c06440179726056c0018165015e09cc0a280010eaa017401182d51272028c3c840159726056c00180af04e6051418d800b00020e240bb8071059a017c3ce8469100e0dca009cb910be61d0c3d180110c921afc21d86d906f5004655f8b25108e2c0422280790dbe2242004cc1714dd001e18b8b9a80072e6c18b80111b4626d40018df105c22e545c980151736004c702801903623cfc0ad8e3100020c6c1868eb90b26101c00b8b911b6a073c0048f1d000e2e4c00b8b9111322e6c186831b172a004c0ad867d003e00445c98015173606c4159872302120c7c3cc801717220c6c5ca8013123a314c3948b6d019e006c1b481630876100a00dcb931132004c00a818902b600040be807d0036278c26587d2803f0084009867d002a2e4c0ad800102c6231423481610a65001e01380fb01d63c2c2368d37026630244f6801f17a23e4400340279726226400a801302b600042b9879b0e32043c0ce802712a21aac34c80b0804f1a6c356886a804317cc320864f0d3a1b1a00dc6a900ee0332004cb93002a2e6c1868013172a005c5c881cf03120c7c18d827f02b60464004801b0996008462980270566026c33e88310e461e643548109123d009e5c9801517360c340108c53172a005c5c88009002606240e781190036132c18d80010ae61e6c0b3871901e629840218a9114b22a3c20689e100ee06b2010cb93172a00545cd830d002e2e4400480130312073c08c801b0996020c20880ef11320c6c13f815b000200d4010801500262e4c0ad806d013619f4063883103961aa446840218ae61e6c0b3871901e629840218a93081a2784098401b972622640ad80010c42194c03f401788220d440088b93002a2e6c0a780170322008446e830d172a0c6c0098027123a13847bf889b0cf2006c53e88c917421a8c02485e90cba1b1c218808f072a18ea00dc1b11e7e3b3470280111b4626d400c8e311d72101c5ca85930d6e3c2c0018df105c234dc09989ed17a2018c0a08a2f1046004c33c801b0029009e00b8b9b0022053c13f8515032a1cc401f8011038e2e4c5cd814f002e06440108b95002612045d08ecd1c0a00446d189b5003238c45cd81b1061a3ae42038b950b261adc78580031be20b844268bd100c6050479f8d370266208c584813708d629541a180270026) (ReplayFast.packedGroup 1 0x173608ac5cd8003015e2e4c1398145000a000418b8b95001e0c340048159000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000200008000000800000000400008008a008000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000200008000000800000000400008008a008000020200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000200008000000800000000400008008a008000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 75, 85, 87, 91, 103, 122, 159, 187, 205, 230, 234] 0x4400000200008000000800000000400008008a008000020200060000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
