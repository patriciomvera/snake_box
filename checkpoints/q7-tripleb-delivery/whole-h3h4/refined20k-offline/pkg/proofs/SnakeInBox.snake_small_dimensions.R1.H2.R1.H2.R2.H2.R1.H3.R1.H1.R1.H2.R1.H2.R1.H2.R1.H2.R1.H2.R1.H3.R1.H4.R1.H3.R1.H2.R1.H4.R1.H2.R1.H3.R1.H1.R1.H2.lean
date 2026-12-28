import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc9d8c240)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45588b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xfedf63ea)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1be2844f88f) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xe3dc024e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x114621440)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd7da8248)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c416)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf0dda256)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb9d6c236)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd1d9c244)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x131832)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x11ae2e26e)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12681c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c456891) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1348b8)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5d03a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf8dea25a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x128e4a276)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xcdd94242)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xba16c0e81b)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1025fd260)) (leaf 0x3a43c86d0d61a834c61052)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe6dc6250)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2e45a835) (leaf 0x2bf))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11762726c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xdbdb024a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x10ce12422)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023e470881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf4de2258)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11d88a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x125e44486)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 23 4 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22844c889) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2342)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x106e0640a)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xed5d33a4)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe0dba24c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfbdf03de)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0xc658523e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x13c8c8)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 24 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 17 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcbd9031e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45582b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1005f93f0)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1288a0)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62dc59833) (leaf 0x2b7))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x115623444)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd9dac248)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e41a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12c828)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3345686d)) (.fork (leaf 0x1422644a889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x123816)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12a824)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x11a804)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x138840)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdfdb824c)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c456831) (leaf 0x15587a))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a268)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfadee25c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x16625449883) (leaf 0x129e4c496)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(prev h 34 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x122814)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2b45588d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff260)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe7dc838e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728e3)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x15224444809) (leaf 0x118e2a26c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdcdb224a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x153876))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x10de14426)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d8aa)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x126e4648a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd5da4346)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xba16c2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xeedd63aa)) (leaf 0x1be33c658c7))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb7d68236)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1398c2)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4d897) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe24e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x11361f26a)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x14620c11803)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12f82e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcad8e240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xff5f73ec)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144858))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe45c124e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x114e22442)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd8daa248)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d418)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xbbd702de)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13a844)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644b889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd259d338)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeadce252)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x13623445883) (leaf 0x11be3026e)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744a88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b724c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c456891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x110619268)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12e82c)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xc357f2fc)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x12964b494)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 34 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xced96242)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1422741081d)) (.fork (leaf 0x1622b4558a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c738c)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x10ea1b) (leaf 0x117e2826c)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdc5b124a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x10d613424)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xbfd782ee)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x14224447889) (leaf 0x126645488)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(conC h 6 (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de39c678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3344)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10760740c)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e4748b9)) (.fork (leaf 0x15629c51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xeddd43a6)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12781e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x102a03) (leaf 0x13583a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11620c05803)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc758723e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x12c651278)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 17 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728c9)) (.fork (leaf 0x10e195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x121892)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1308b0)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689510))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe65c5250)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1368bc)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12589a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x10c611266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbdd742e6)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x125643484)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd45a1246)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x106605408)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xecdd2254)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x11de34270)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe05b924c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x11161b268)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfb5ef3dc)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x12a64d498)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 34 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x103e00260)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1378be)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63cc59873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x10e615428)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5602c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf7de825a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x124818)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12b8a6)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe35bf24e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12222408809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfe5f525e)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x120810)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x13d84a)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xca58d240)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45582b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xff5f725e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe3dc037e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762dc59833) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1b62744d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd85a9248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xda1ac32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d264)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf15db256)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x12363f272)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd1d9c336)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x1318b2)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea5cd252)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb255d2b8)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x11b62f26e)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdedb624c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c456831) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x10fe18268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x6a054)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf95eb25a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f23c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x12964b276)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xce595242)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x10d1ab) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x10216d) (leaf 0x1025fd3f8)) (leaf 0x10f1d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe75c7250)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1722d452895) (leaf 0x63e))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11762744c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10d613266)) (leaf 0x3b03e0700d91ac3504c058)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023e460881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf55e3258)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x126645274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(finish h)⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x107607262)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14e29451883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xeddd4254)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe0dba372)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c436)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfc5f125c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0xc6d8623e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x121812)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x130830)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe5dc4250)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13683c)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12581a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x133836)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12c8a8)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xbd5732e4)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x125643274)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1722644a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x108a0f) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12a8a4)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4561234)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1388c0)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdfdb836e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ee1dc39857) (leaf 0x110e1a432)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef25c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x12a64d276)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 123] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x122894)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xde19c17827)) (.fork (leaf 0x1da2f4568ab) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1035ff3fc)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x129822)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13783e)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63cc69873)) (.fork (leaf 0x1422744d895) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10e615266)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf75e725a)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13b846)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd65a5348)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b264)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)) (leaf 0x1e639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe2dbe37a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x113e2026a)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x18620c21803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12f8ae)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xc8589310)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x12de54278)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcb58f240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xffdf83ee)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x128820)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b5))) (.fork (.fork (leaf 0x102181) (leaf 0x11562326a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62744d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd95ab248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xde1ac33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf25dd256)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x13a8c4)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(bitC h 63 0 0 (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105e04262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f891) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x11c63126e)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b736c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x110619430)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x79072)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12e8ac)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc3d802fe)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x129e4c276)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcf597242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xea1941a825)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x102dfe3fa)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728e3)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x13224444809) (leaf 0x11862926c)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xdc5b1360)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x10de14266)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x85)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xc05792f0)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x16224447889) (leaf 0x126e46274)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1328b4)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1662ac51883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xee5d53a8)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11b806)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x139842)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x1358ba)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12620c09803)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcd593242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x101dfc260)) (leaf 0x1e634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5388)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bd))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdb5af24a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x10ce12266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b452825) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x11d80a)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x125e44274)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722844c889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd4da2246)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1942a845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e891) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xed5d3254)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11e635270)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b9370)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11161b434)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f88e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x13c848)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd159b244)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b45288d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb155b2b4)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x19226444809) (leaf 0x11a62d26e)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2744d895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b454831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x134838)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf85e925a)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e88c)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x16228448889) (leaf 0x128649276)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x124898)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf05d9256)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x12263d272)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x11462126a)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfedf625e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x120890)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b40c5483f84de09ac259483d89fa1dca410c835106e035606a88de8fdf22dc43d882711911fae00488bd1062225c46647e18d9e262436947a590d6265443347a38f6e1ee422347a18dbe1b6425a479f87761b7c3514785857e0d1239fc73f0f091d4e3a987250f0b1d0425a477389be1ee425d475591be151c4b985408ea7238c39083df0e49082610181ff0865081e104820708651d466c18d928ba317445e147398ba22f02398c5d1177d1cbe2e88bbc8e4717445dd44f589ea2b52389c4f515a51c4627a8ad08e0b13d4567470189ea2b32281c503158d1bee2818ac48def140c56146f58a062b02373c503157d14ce2998aa68dc714cc55246c18a662a8a34bc53315411a562998a9e8cfb002c54b467b8c66291a33cc633148919de3198a428ceb18cc5204673845228822fdc5fb142119c62fd8a0e8c5b18b450146358c5a28022acc9f30c6a15644f2466f8c6a2782205c8d7081501a646c8068807f236401f466d9136199c3fd466b91be151c4ae85448c87114c46185f08c7b083c219463b89b21512254c54b098e14b2253c4a7095223ca31cc64f101a1f62317c64f101a19fa2ebcbdb0cd22f722e8cbb700022ee2069c0d311bd029e46c84e5014d163e46e852d12a614aa204ca1914360176204805d11c514ce54d84e71539140e55d84e5157913e656b8ad909ef030446e850311bd13d656484eb1595093e5448a87122a2982005c00b14ea2a12005c639049e18cc5248593147618bc51385fb142e13e427b85330b1e174427a800b1b22363c4d3400b801626d227ac4f5138517462e889cc8b1f163c4ed45338a6627aa27bc4f713f513e62eb8a08849f18cc2c982290bf618b452e8a5f149a291c51b8a391456288c5088a030c76156427c89e313ca277c4e9824f13a118ee4f9848513dd18e63198593045229c45398a610c6e29645238a39144228644848a1a8c6f29845258913149918d631a89cf096e274231ac4f913a518ce51e84e9147d164e114862f144908a631986350b26156427c89f513ee27bc4f189e513be274c11489d08c6b18b450246338bf6284a317c62f0c5a175c503462f8bf62852316c9fd000627fa2fdca0b097228322ebc4f70b2627e227bc53309ee27a2299c58f0a6627622c7c5d10b1e272a2e8c5d10bae363c6c689a48baf002c4d945d189ea27022c9c4f70ab2279a27bc53309ee275a299c58f0a6627222c7c58f0b2636346c589a28b27002c4d8458f89ea26fa2acc4f709f2275227bc53309ee271a299c5330ab2362c6c489a08ab3002c4d7453389ea26f227cc4f7138a13e42998d871b0a2672299c00b135513e627a89b889ef13dc27c8d891b0e267a27cc00b135913de4dd84f591b226da005c8d5135100260048951001513ce004894f001513c6004894d001513be004894b001513b600489410015001e004892d001500160028903000d13ae0028901000d13a600288ff000d000e00288fd000d000600088fb0005139e00088f9000512e600088f7000512de00088f5000512d646d88d711dd12ce46c88d511d9111e46b88db11d510ce46a88d911d110c600588d3001110be00588d1001110b600588cf001110ae465800a8853231c0054427916a002a212c8b30015108e458800a884322bc00543f9915a002a1f8c83f00150fbe41e800a87db1e8400543eb8f3e002a1f4c67d000d0f9e33d800687c719e400343e18cee001a1efc675000d0f76339800687b719c400343d98cde001a1ebc66d000d0f56335800687a718f400143ad8c76000a1d5c63900050ea631b8002874f18d400143a58c66000a1d1c62f00150e86316800a873f13e4003439d89ee001a1cdc4f5000d0e662798006872f13c4003439389de001a1c8c4ed000d0e3e2758006871b13a4003438b89ce001a1c4c4b700050e1e25a8002870b12cc00143818866001a1bfc431000d0dee217800686f310b400343778856001a1b8c429000d0dae2138006869f109400343438846001a1a0c421000d0cfe1f88002867b0fbc001433b87da000a198c3eb00050cbe1f38002865b0f8c00342df87c2001a16ec3df000d0b6e1ee800685730f6c003428587b2001a13ec3d7000d09d61ea800684e70f4c0034259875a000a12bc3ab0005094e1d4800284a30e9c001424f874a000a114c3a30005089600383a10009086e003839f00090866003839d0009085e003839b0009085600383990009084e0038397000907f600183930001075e001839100010756001838f0001074e001838d00010746001838b000106ee0018389000106e61c08008836f0dfc00441b386f600220d8c379001106be1bb800882970dc400441498662002208bc32d0011045615c80088223075c002410f83aa001205ac1bb000102ce0dc8000816306dc00040af83660022056c1b1001102ae0d78008811f02d4002408d81660012039c0b1000901c6057800480df02b4002406b811e0002030c08d0001017e0398004809301c4002404780de0012022c0490009010e0238004805f0114002402d80860012015c02f000100a60168000804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d005e002801d000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x272440c88050cc6251422389db07fa274a4e3c9c711b623744eb8914938f10944d389d1138e139406b83210646136c27089d8938f237401a800311fe208c4e349e1883e24b446d88df11ba22bc06d80d5134e139448d831f062e0c8c4f0813d03020acc1b889e513c5276646d89d913a30dc4201846f11c610f44e8442591c2236c46e800d11ce2684306818301f6109414681f50422238c4d789e9896e004444e85a709c2111c477c66311dd279e0fa88e293ab253c4a486ab0f4212d44ea86d491db237448a82b306e217f44f1881f104e20a447687e493cb207c413882911da1f96159849f093a26f43f249e3929e1aac4db89b5135612d24e5c2b3093a26f41fe89cb115a111a4f0c8b5113a06042c485a693b7238422488c30bd5275e46d88dd0bfa208c4eb49d98f4212d432e86d50d061a04146844703ea0ff447149d7929e160444e88b50b5a25241bb87a1096a1a844eac64d0d06274e47189d183ea0a324e7c24b065620024a6c94d1acd27364a68d649397209c40f877d07fa0acc3d1849f0fcb1f944e4492f925e238a30fc80b101223ca0d4c61f035223824e2c43d08dd222e27e84df1115270640c88f2935322f44664397912e224447940198032107c05440a7814e1242195c3e107ce1a72177c8e1030a248c0c042b38bfa10ec237424b87aa0f5c34e40a98c4226c2053c95909250066159801911c901b632988e280d3237c17982ef01ad006e35f86b30d41006646e88230656008c01488df004a00cc12589a51352107c46e8043006a009c0018017001a006412589a511be107c46e80030bfa10ec30f846f125a0dc400d831b01ae13940a389c711fd006e12589a50d5623742fe88df11ae25244d588b5136a051c4e0401991c206840d48069125a01b435580190152006c18d80d709ca23fc1bb89c5072e0e6c4d385248037237c0218035004e008c00d84b7001e029c44e80d706460fd426d88ff073e1ff24e4c5fd087626f42378371093a127c25a88f30cba224440b8804934f117c233849087eb000c00e88d3134e0fd43d0862f0969269e44e87a30ff613844d38446938f26cc4e2c94f0c9e12d24e1c2bd0605270619180d691af26943558371000600743d084b511ae18ba195c0230052237c1258043004e00cc01280351352107c00d8017001e003406d80d506360c8c19589a511ba17f421d846f06e2208c46e85fd09ca269420f8003129e26dc25a89ab136a1aac30b892c8657060409e832b00d126fe4df87e5096926f645f88970c3a23323f2c9bd11e61f9440c8802937b26d43fd8819137926fe32e89b50ff6205c4dec89711e526ee46e85290726149a4dcc6830ed926ae4d588dc936f19741f089b58ffa266c40048d386f2234a4d9c39b072e1492230c46108d21242469c8d3096925264a488dc935326a420f88dd006600d40138029004a092c4d189a511c2239c3068183030a03ec09c862b127d26c63ce83cf125926be21b83f2935b0a7447149ab873a0e6429249a98052092c20f88dd006600d40138025134623844d288e70c1a060c0c2813911ba208c0128029006600d446e89a311c2237c01389a511ce18340c281a9030603ec4a789a7006600d400184b7113a16b42d3838f09c2111c21b84730932193c25a442591ce182c30184b7001a10f42218473093e10924d3c647129d26963c18777051d268e46789150f060a3a4d0c8d5122a23f447348d391a60f8c34e499f88921a0c23786a106e21e82195c0a700da0cac054499d92ee2392497c231125e08ca469c37911a5263625a87a10d021904351497d91ba152c25e852e92ef237c19080d485f7343417d8d0e92d720ec181495d8daa257436946ab8d561aec350495181e60d124a7c69f131a1a723a5c74b11e525366b084f11ac5252e27187fa884b1a0c3c9893b084925261c5838d0a4924a61e78928928b16342c5844692831e8c43147e591221f9447b88f3103e1574420493f913a138c2d349018e1224022f4c5e9130217ba212c89d0fd61e8c2d688f3084a1e9249dc6dd103e1a82496c48b12ce1232494c61b0876122a1fcc8ff0b4e0fe444c88f2924b161c2c28446922b17f421d846c92271e0c484c93d051d0cfe19f844692072384082818091ab1ddc46a48eb870a149a457c8db11d617f445749018e0e111a06dc0db11bd232e35088cb11b123fe2d8897f0b5123f6470860d01f2060a47dc37b072e12d247cc53d12ee14fa47bc6db0dba23ca477c6810c8a23bc34f48f5913a20d42d385870b0a1e8c22386630ff523be414863f11db1ed418248eb91c20614474c60d11cf11b44b3846a91b71e0c3bb829083172384306818a91b3237429389770a49235e1bf87a1096a0f7c34e48d58efa1e0c4718201051d234e1ef84b491a31b344c686ca919f17f445548cb872e1e82463c8dd0a4a1a841cd87a0918b194c43e87d49183061447048bb92da22ea3a9c75311c522ee26184470d02191c34f45218f4619b20c0c18111c1110e386858708860fca28dc51b0a4219aa45ac581116722742d348b18e16111a1b9c4f106e522be455829108761e0c23648ad8d02191434f48ab8eee112423648a5896a1e8432d86d29147237c052831b01a522563a384b4911f227c2d3488b89ce15e426084ba91131384223488791c2064c07c8186910b237c26f853c8317) (ReplayFast.packedGroup 6 0x97e47088dd04be18340c180fb00d1097e49e89a5129e238446f88dd11ce26ac4a4893911fe0cbc20e89ad123606744d9899f135625244d6894f0f3a0aa449e88df1126226445089b701ae26ac46e88e5060623f43da82f104be132432987db0a4a238c43b855d04e21e9a4cfc5af0c8e24921fac025004e06b446f83f503520bba1fac0a90086009c0128023006600d425b81ad11c21e74014893d11ba0fd4306818301f600a401a8025134a22744a784b7133e126420884910b4e10dc2708647088d267e01a8025005226944a780030c9e12d21fac00307ea24f44d288e7133e25f21fac89d000624f44d288e7129e0fd41a0832f096a1e8c125832b0c82268a1fac79d127a269449686ab00360fd2034c9bf11be26dc4728069060526fe44e84db0b4e16bc20b839f13591e9e47b87a711e526de18d88e4936712742ad86309237237c06d891b01a926b644e87a313531ffc4c48802934722243ff499f86820ddc46f88ff09ca035c18d88e492fb253c32784b492ef0c6c472493993662372475c38711d506b60548033004a00d446e80290bfa160430b81ad113a244a0d6c8dd1272185c3ce843b000624f40d689a5096a193c4a74939927a268a489c8dd129226cc2d74903898612ea314c629135123f647e88e4890b11ec242846e8dd71bac3d348fd8606250c18348d791ca0c644e147e588f6121423a462b860623920dbc89b0f461ffa0d6c34106e212420c5cd3b09de34f2054c025004e23743dd81ad006a00a425b818b11ba000c1e7879d0152237441188dd0f3a0f3c30d843b0c4613fc4dd83f8815302a441488e5060e20ec0f688d10cba198c0db83410c5506de25a81b7065e18aa0dbc44709fa25f2054c8dd11b2132405483f8831723740138025036e23843f2860d0372062a3f2c025006600d401488e7127a26923ddc5fd0c1a062c0dc88e08c5726c431582ee81530d0405443f98f3a0f3c41a83f88c470d041b8849687f312d432e82af11a106e64938182836f237401980350052009449e89a2835b00cc0218035004e00a40118025096e23f446f890311ba237c1fc860b0f3a000c21d81b7123206840d6819f01ae17a441b81ed0a0a239418b81b906820cbc3d184470d02198c36586d508f61e841598699064506e646e843b0bd223943ce81b9137a1414001849108c2122c24e849f127a0aa4311881f104e20a44798397060a13c43dd88f1139220644028663128a111c4ed83fd135a0a3a311c93d06e2000c0a388d6836f237446f83f90c161e7406d80d5104213940db81ed0c460acc1b887e5129e278c4db88d1096a198c4dd8505088e0cbc46e88df07f2182c3ce882101b613944f186171259240e47081a105dd23f601280270066237446f83f9006a00a4473893d1349232e47081a11205231e6428271190d1e9e24f87a68fcb207c413882911ca0c1418b87bb0fc9188e3bb89128c17237c05280d7063623921fcc5fd11c206840c5413d8bfa23f209cc4b50c9a1ca200cc8c7004e00940198035027a006446e8003005212dc1fc813d004a0064014802711ba12dc0018033006a231c411813887f3208c46d899f11c623a434186a10db6237449d893905de188c470841f1196180c306860b030603ec1fc84d70f420ddc4dc85ac9197107c49c82ef0c46237446d88d912ee238c47486830d42232c47f84d70f420dc421e846e9373224c44c88f6933f253c46e840307fa22b43268977096a111c2a584fd0a55232e1bb88ca92ef253c2018976834b219c4c0886c8273237449c88e1034a183409c41a59272238420f88dd11b20bbc1e7899f034a24b209cc18b0272060a4cfc8db129e1e4c47489d111c625de1fe88ad0c9a111c25e84b49273236c46e85fd09fe10944dd88e3133e23a614889390519231e09e80250052009c019803511ba006445788db118e23a431188e1083e239c306818301f624fa47ac4e311e923ee62b8c6c91d3238409c88e9030523be66584ed199923b66ae89cc918f00940148033006a237400c88db1229174e3c98483841a0a3223fc6a10db223ec46343a98cc60ea4400442591ba17f44a788ad0c9a100c1fe88ec864726ac4a48800828f25244f1413d896e000c01280230052009c01980350086006446f88dd027a06a445788df03520bbc19888e4827b23940a38025005200cc00c88db0006008c01380350086107c46e878b0f261e6c14681f50422238c191813d084a0ff44774425804a008c0138043000600a401980350032051c3c5879b0f260a3410881f511c60c8c09e841f08490cc646f81a901aa0c5c18f897701b6246c41084e511b623742fe82b306e2120c23f88d10cc6197425a89bf11b60acc241843b0a0a174c4e5844711c60cc40fa89b9051926fe4f289ba91df12dc00889e911de2492191c8db083e23742fe843b122a0acc4e883fd093a275c46f88dd096e004419181a10bd2141447784468647237c46e80db01aa228c272831706461e8c4e3881f104e26fa4e3c8dd115a273c476c447096a14144dd4147828e239209ec8e111be068406d813d0301051e01984b7000600940118029004e00d4021801911be107c49688db13c2271c46d88df11ba06840d5814711c2035c2fe843b122a0acc18d8321062e0c8c2f48371093a127c4de850511da275440f882710520e5c47983050f6a))) (q (ReplayFast.packedGroup 6 0x78e0ee81e30865278644e858110410ace1de82b28aa72c2c2a98b0c93b30b2421943af896e1a141e683ae8c77237c2a5863a93af237c3aa88430a9e12d24eac30911c9273e4e789f08c5b18b453e49b7936e355a4e9c9b71aa910262048a1c8d6b1ad451649d18a7e237a48bc08101ee2642095c127122e04aa4c8c4b9040626422decb5f0b7a2d823a1cc850e86321a48dcb9d0c4e2e6a488cb6d16be24ac5b0488f98621b846194875883e019c2d346e3851a244414a469d88a6179233ec425040a0a4a339c7a1123612d206cc0d911bd18de43d887511e518ce0fa829285570a6415582948b2710744474533821a042c21942b5856a142620e848a8a07237c271853c89eb0ae416f869c899f12dc1d74479899e237222dc4db0b6e16aa114c26d04d223c2005c6e313a213d428185fb157214cc3398509001608a42c98633152e2a6431b8479149a2a2422d8a1a88f3288451c867d149a2a2423c8a2a8cfb291c5198a4514b629b453a8a808a13142452a867d049e29a2339c67d049e19cc5368a8300162a624e8c4f915c51b8e5728af68cef13e457045fb8dc619dc3168a830bf619cc5374677952a18b453a8a7c8c5b17ec5358a690c6e156452845fb8ab2142452b45598cee27444e985fb0c5a273c2ac49d38812287a4e8c6b5145d273e4f683d113dd27365d480071755272e5f7800517e127265fe868717fd271e65e879d197d270e69488251a4d26de6a988811aa119ee6b984f31ae919e66bd80091af919ce2848a5b0cf61ad42c98a368a1319e428484090ce5142635a8a3289f3237456b84f911c2142456c49b389c618542d7499d96be05a45b046b59452107c51546ad8d6a1ab4402499180aa01324c3c3bd0eee253a4bfc777077a1a2434f497d838e07740de4951876e14ba499c4d90a85246e32686a692331a8435383bb07aa12d2482c5b90b6e1e8247fc4010b39236e37f83fd07e522ce3da8437886e10e422348b1882212341bd85ac915f237c2a08843065a12d2449c7d9130e1f6a1b5c36b06fe123238fc71f11c5210e46f853d071a1502410c863132221aa31ec20b0c79205e229861b091514a629488dc89ef13dc28488e09027237c1c583930a7d1ed624783430e9b126c25a474981de03c421942f981e2013217bc2f705f212ca03dc07700f610ca390c2d905ae10ca387c8e30ca61dc437c887d0c510d0e2478343091518a639088e289630d241628344895f055425944ad895e12c447944ab901e202c404880d096a12ac25688f28c4734344088d0e8c17049448281288a7b14f446f458991ca0c2449983048acb0da44a845138f6a18aa288c3fd08d9119e2b2856111e5110e2b1856911e5109638688b0881b1a24223440b87ea138c44e87a30ff50e561cb8804830b23842fe818486631e8425a86410d490c0e18c833085e3238430b85810bd5097e2fe85e683531d343a484b4830b238427f843b0c3617a20c1c3590459051e26487de8153246406b40358b8e23ca019c65d136a00a6409881711e5009624c840308de238c21e88e88033009405480290066236c46e8035000612dc00680190c42208c1e7894f0c9e191c329892511c623a43c9843d030612d418184c9088e236420b814708ce125a0c1c4990c4611ca0acc7a10d41051e21b841707e6110c387828c81b71e54314406996222c9a021cb5f02b22d82013c4fd1109006600c882311b9008e24e849f072d00660218027004a008c0198035003212dc01480030152097c06d88dd05e2061419789630352246c0a385fd0c1a23840c1858900d10bc601a8025005200cc05488db0086009c0118019096e000c12f80db11ba22bc47389150c4e183447081830b1201a20a3c05d0432237c46d89bb072a24e446d88dd12fe0bc40ce89b3028e13cc2058653129d102e47188e9087a1a0c45b88c91086117a178c8db11c2276c21282f0872b244c2c085850ae22494456840b081a0e54289851088bf1e4c3b642f191d2238a0d4c4db113a0bc44d6418591be23740c289491272182c47f81a9123506162fe860d11c20614313845e8c17227426d8939135616ac2c389ac8663073c0f74147929e224c44c88f70d421a0c474806c827f136c45940db91ba1eec4dd88db11ce237c4a7864701b60cbc223850511c2068417740db91b6237c46e87bb11ce25f447188e90f26182c06d8219028d036e49681f50352036c4ce882111a219a4333825d027e060419888e492fb109447081a105dd051e00d814684bf009405480290066236c46e80350006009c12f85fd0c1a23840c28627136e117c1a0897c936f00940148003006600d405488db129e25f424c8473087a23a432988e2934f10442d649a389c226b222fc46708be269c4cfc95b0929097e46d88e7129e097c47489d111c6193425a493d91c213fc2f748a191ca0b3c18c862a8e531ca44714839907223f23d3c667106a23421fcc8e5059e0c6c315425f8d0610f4350846f09321e82054c8dd006a00a401284b70152097c41183031046188449e89b1134a105c4a78647088d0fd631084170b0e24fa181c8dd0a9613f425e852a85e323744d5839f0bfa18342d788e10b12060a12fc0a9000618844d8841107f106b60c188e0815302a441188dc815302a40218027004a008c01980350032237c01484b7035a0fd412f81a905dd) (q (ReplayFast.packedGroup 6 0x1f52521c7ab0f5a111a520c647108128fe05f88dd0bee13dc2f74a3d882216e42d8c5b112ea16b251dc0dd01c620fa51cc101012128de0c9807f01da063251ac4330e920242519c80d101e12d212fc0bf11ba13dc12f4a3181ee03d44fa40a991be02a406a491f860a247c18549d9858e2762501c1cb037927fe0df81bc8be7183c2f985ea93fb027c4f549fb80b608b24fcc34906890be6033805105f127de22583f2854f0a9c3bf88e293eb07940f384328fdf1ec43d984468b7f23dc2df87a08eeb1ec41e9c66110810eae1e983ab0ff5181e6498c95118e31e462d8c6489e71dd427986070fdd27ce6778d0293e333bc67f471199ba32d438849ef9916327a4efcc6118f527766308c74939b30dc62549cb981e30824e4cc0f184d246e48d89c893872d945bd49b796ca2e024d7c6e7169d268e59d8b4e8ea32cec5aa46958d2a2c9a391caeb16091ad65758afe8ce319c44ff8ca08ce3175c4fe8c8c8baf175c4fd8c768baf175c4fc8c628baf175c4fb8c4c8baf175c4e68c388baf175c4e58c228baf175c33886b50e462f322ebc5d7182119c63a8867113ea2e4a3a8c70113e62df2380c6eb13e22d9a375c6e713de2d42373c6e713be2cf2373c69513ba2ca234ac4f90e022c4a27cc4f90dce2c0227cc69509f22bb203bc77b09da1baa026c4b900ee014c081804c8e271c241fd84b90af610644d7437583aa07444d1431386ea0c4a2acc5590e2518d62ac8a790c6a270c54746958ab21a543a88a7a8317062c4db49cf939e280a517cd0b1a3528b66848d1a9457342c68c4a299a123462513cce919f528966748cf8944732ac3984a219902326250fcc83192d28766408c969437315c6374a19985a310250bcc2f188128566168c42942730bc6214a118e0a30622e8cb870ba1283e5c485d0941b2d745b84a0b96b62dc2504cb5d16e5281e5998b468017002c58f471394f21a522acc7130ab2294a389ca4f14cd19e66b586788df735a433c46779ad635ba337cd691add17ee2fd8b06801717ec0058b088c5b19bc57745fb940e19dc38986fb0c5a17ec55b4a078cde2bd2502c66f15e119e66b68678929b357c4a649b79a9e26da501cd4d136d274e6a589d2940335244e9418b9a4a062a4e7cd230315271e69089ce8e73347c39c473199761cc2397ccb90e5d23be65b88ef138e3312477c8ef19a527fe64489fd98e627ee62f89f9989227de61a89cd983e272e2eb8c0c8e0b2f5c38246f797a61bda37acbcf0de927265e586b48baf1c8c4e489cb1792175c5ef49cb93962fca4e4c9c9180117465cc85d08d2f2e5c34b4675972a19d248dcb910ce11c8e4fa8723139a2e3c48d8b9e939b27345d649f596f227ce5b189f1969a27be59c89df964a2776587870195fa1b9e27c8ae88d2b2a3431a44f9938613e438086e7155a2a2c34a44f989f22b6a4e1ca770ea3293c531440993be102233dc9dd081119e63a886790cf635e233cc6791b011d463a889c30cf635da4e1c6791afd062e0c58d39138634ba0c5c18b1a85273e4e78d37138634b24e7c18b1a811ce639c8d35138634aa39cc18b1a7d1cc639889c719911cc64778cd68e5f1cbc4e38cc68e5f23bc66a47118e22271c661471191de3342382c7050e22175c5f5471193962fea382c9c918111bde37b87050bae2f9a382c9cb17f11bde4e48c068deb1bd437b85d717c51bde4e58bf68deb272460246b58d6a1bd42eb8be08deb272c5fa46b59392300a2e8c5d10d6a246c5d346b5939a2ed234bc7390d2e246c5d24697939a2eca33ac7310cea246c5d14675939a2ec2338c72f0ce2246c5d04671939a2eba337c66f0e2218b455986f68cdf13e456f46358c6a1c1437a8697155d18d627c8adc881319d435a84090ce218d433789ce93db34c441b8d328a7f1ecc2628579097511fe1bd847e804b009447343a391be184c24783a30a7d024627380bb013e024231fc0010d1a198c31f493391be152c49949bd89720144026497d91c2186c34e47578f3a1d5c1494961800225f24a8c8dd0a9e254246dc4b911b5240e2738902895b12e4033804c85f312e417c44ab9012202c25684aa8a23139c05c80a10121036e22085108013002406d4027804e237a2e9c79d0ba5247625c89ae91d700244de44a989522372317c0050c5d1dce2738772907b139c41e488b88de258423a418791c206b448e81868c6323ac46e45e98f72222a274c5e911c101d627480748a83150446f45478a8e237a003c0070c61150e2a188de8a8b151446f452f8a5e2372116c22d11c52106000863e8fd713bc420467f800a19fa1bec4f306f917ae2f588e08bcf179c470443589d210d2393c72711c51e463c887ea837b00040de47258e4a238a1f2c00307c927ae2738090845708ac471422f845e238a118c23111c508d611a88e2857713b415d42338466238a27dc4eb09f527a625c804c806312dc01840d781ae237a0ecc00503b102de27580b68097000c025430986122392182c30511c90c1e18388e48977139c25d41b5800e06d2185c30b11c914ae29588dc8a4b149446e452d8a5a2372293c52711b9232627988c8919b002446645ed8bda23824f2c18711c106260c488e087e712e41f945ef8bde2382360c5e511c10e0e004838287830f0446e462d8d8218b45488a8709422a22316ca750c5906a664281a9190d) (ReplayFast.packedGroup 6 0x20fc4974b7d91ca0c84061862a96f30f3c41a86ca96e72d7c0b38b6096e3238c02d835904552d9e2c0889f10c518ce14f863296cb23840c981869513227427185ae950f238c14f892e949b2a242508a869497292c21f8a4c95df238c62e88c715dd2d8e51987a913511796470858111c20bc430b89790bc92d763d48a330fb52d6e47080bf034206225a8c65109692d3e30285269037343440d8d0e969b0efc20484f900d21a542a98afa928f0c144a38306968f1a3c59ec78d0ed92cee46f81a11673029406c497b984a302c60945639616158c46e45a98b5225ec2d345598c2e15fc2ac4b359352199c30f88310ff52cb63408685088d2aae2dc84110b550fbe1f783f11005242603f8193030d0a46484829095530abc0fa825c801710245728b2d001519ee66c87af19b51026554847915550efe20483bf0cf52cc66588783195d2cb631685fa9653113420b83f2903b11441e48a58807301fc55c401980720064018481b903a206c25a42a385460a944784b2785520a5a444c4111162169c1e5888890832b8c53884b28cb3190432c8840894b12944014b25853e0a5a58fc6470fa92c762268451088d2c4e248827509152a7e24d83b9153e257e4af846e9623127424f88f292af12642088494923b12d41e287b491f312642088490806f006401b803091330abc3ce87a115962922417c417123920a630283bd11cd1c9e46e8823099a2362392c49d0c0211d21eec6a107ba1a7a32bc3bd11b907260e481bc86bb0f14153c41d1259073647088e512ae0d740e682a7018e0be44fa42a791c201fc0c981ac839b238403f8abb11be237458786e3051e1e7414f88e3079e0a9c0c982f9035a031c27b80c9086620d40e688af0cae2bd41b587268a8f23e446f448d91be152c26c89d0871f0e3c4e8435d91ca238403f895706ba02fc46f848d018e27d44de841f127d119e3cd84a70f16119c1f244a587b61fea1aec8e100fe255c0c981ac868f0d741a38344891b2394470807f12ae237458786e3051e20a43ce829f11c60a9c252887910e6064c0c381ad11be13dc1e7882f0a8e2b2420888b1091a226425144a591c201fc14782a7053e238c371879d11ca2c3c4ab88dd1052064c0c388df079e151c3928ac88947129425188f28e4b2bd4392495791ca23844ab81e503ce2b5a4abc95711c201fc147829f10fa238a414c07f0dc620a41474b0f83be0abc3714b098cba18ba55bc7a1156e12d2583c8df0a96135c3354ac98f422b22582c7a1096a193c353495791c203e444e891f8f52219a2a3c8df09ae151a41dc89d158d20a614f88e30f3a239441d891f0dbe20a2254c8dd0a96131c25489570a5d2c0618688f0957723840d08aba95ff152c25a4afd8a9a150257bcd151a2e0bec67e8d0095eb0dc41a0848c95e7340468840e9961603a45864af196be17145b04aef98ca269e63c8c8e8c6b1e8448289a68ab3105c2d3424f8ab2093c31a4aed98263092575cb0b0abe2c32574c417088d2b8e471805704de24ba2a2c8df09b2200c1ce85448b93172425a4ae18cde1bea566c8df0a06138c5664adf966e2cfa56ec34b06892b6e5af85c916c12b662d6838f0b4d0de639483790c511916322884083c307840ed843282030404081843295af03d407b8432923f247c46f4ad5878a1b3a414c3bb1052260a569cc5d18c92b465e28655178d12f625e84ba959f227c20e8593071e16b2566c27d0a892b2e3ce83c50fc12b062da8ac0959312d4339864d12ae1a92392c36b0e49151e46f854b0a8e274427b896a958f16dc53d4ac58976111a192c1a7064a0e0a561c4f711b92b062dd88f2957f31f46494abd91ca077c5484abb817e060241dc2a704f620ea55cc29f051d2ade32786a2956b208c3cf4ab3817e237a558c9cf138e2534500866f11da1bea557c5b9096910d62dc8434955b069c4784931852624c41474aa789fa1404223495d967e2d4a48cc91f11c920ee36f8213042a25741e386cf10760c2c46e88291231260e35089830d452a96472831b15251e9e1e787a6882b16e420a85ac95471e5c20e83cf09152a861fd83f28ea701fc14f8292899f1f541cc87dc87630ec4267439f873e0e442d7473f892a259424742db8d3e0b6c353413991c61d4c39f840502712a7e1dc849b08e52a7624c841309212a6e4718653111a18a2548ca9111c92a661de88230d3d2a5e20c83f2952b1df41de84070c0a11b2549c8e5017e18aa548c0bf064218aa547c4e3083a229c2d34a738bfa29ca546c499080211c2545ca33148d050609d814101a52a1652f825c950701e403e8432950317dc52d85f094ff20dc183464b8c9618fa53ec7db14660ae416e85248213042408389f494f7136c2d74a79883e122a53bc5f714e713fc2f84a7191c60704135823494df20dc18c86ca8b87031c064863c8b7f1e842e185be94db1b044bc85ea94d703fc07e89f494d3104424c849694cf0ecc2674a6585f21d2421980610245298e286850b088d143e48f88df0a1e0c1252fc41f091520be46f882f0aa2150252ec1a1031922be36586cf07ae22ba52dc5070a0a111a0e6c1bd12c207343654a59876a133a52bc2c3058210ca52ac0a113d50be6107807905f1294e275883e94a30d3c1bd8490949f14144814a49896a1e8432e86d4948f1f743ed864f099612d2522c7db07c2)))) (q (q (ReplayFast.packedGroup 6 0xd640914c73910221fc0914c6f879211122a1c8df078e150a487c8e116b6243c55d45679616159c5864aa391be0f3c30d88428dd330c43748c32932f188455147fd8ff6265c3fe4c6d8c463442631c3c70a9e1502630c0050969317e09481250c1a01742364c598c1a189c0c44bbf87922efa623c1d103aa13f426184dd18ad2e363d989029717230c5dc457b82ae054447845798af215ec2234b1989c212ea57cc8df034202fc4514705971a18345c545fb8e0a17ec4908b028bf717ec58c492196162c3457d892115f131166238211188911162228a6698af1fbc5624c5584022ae2628c4cd0ca61f4e3e989970fa90e2641b862a815f048c0578124867b0cf41c4844686672204199886a989b1a8c4aa86a69897189c30b82ee9627107458947d78fae26143ed4c498896113c2234c438ed21a1c147418d817e0632620c533059a27aa0dcc8e10372230261cc8a906ca1fea61bc8df079e2efa52ec0ed14b930d621d85f0985f323c648874318e227723a5c8e1032601ec0d647478e8e1d2a296c8dd0a9613242964c2d883a309c255861f0f122e9a613c611093a125260dc05b0245305e470819300fe06b260ac64715312efe46f86210a052d4643e8a3316ba2efc2648b5097430b441698bf8941b1e5c1534a0981be039c41f490b91c608cc4858234925728345048b5f16c22d5c4958b4a963721fc3ea4ad18ee21be43b6437188de0dc4236402791be20d40134a858022005431e81c7055e0972513c8c30359289604b851091df082c5cd4467878a119a398c369150919ee398867a8deb1cc451246758cea1bd2382c5fb163519ee5d08a268ce32e8467b440991de322c65243bf8cf62b441df84090ce11bde37b8ad10e0a306a5fdc6f7182d2e8e37b8c1491df23bc5d1472f99521cba5fcc08117f5183630688dc9463064c518812297ab08545fc4bd183c610cc4ec8bd093f7064c03f80bf14b92076471835913f51406280881c971308545c446458d0219125c9c0bb17252b2e1578aca8eeb10ec307849d091d192e3d5864a8a1f143c47245f38be623821ffc7070ee90b062ba83ff13ed072e16081cb13fd07260ee81c88f631c2c3d843af876a0eba4b0c2c703ee06fc4b04a5597aa2382256c2d314a9103e2b783f7081e0fca081c1030102083c2564a6d94da23822b1c56316191c8e5028722984707d415781cf04c521b644d886c984323741de882311b1307e44188689833227c4344c1185a20b4c2194c0f8aee2192606c315063a2ffa352c3b90d49302639081bc980f1fbc4334c058de2226c48f41c985a20722601cca70e5d30061e7853c97ff06540c788f097fb0ef434f4bfb810610ca5fcca3309961f5a5fbc4c509752fd6406865f0ffd2fce25284b48a87153c2a14bf18326049a166c2cb059a10ca5f7c08113d12fb63298a988e231c445124beb8e86238a5f4cc8f01d72e8c65188ee80bf2c2c0758b0c8093012402f812692a711c44a9847295ff153c57f4be78c2e17c25f2c57f0afa111a49acc31126a30ca4f7c9ef0cf509361268c70881b1a2c20646cf8f260f3c3674bc791be02fc5e34be38f26122a20dc56f08362a82023c123008e04a25f0cb4b0b7a2d4c5b44b4f91ba0ef45a74bdf810227d2257c153095d2f761008bdb869a0d125ecc4c90fa92dbe470807f16c92c061878b0092232dbc4888b4b16a52f5e0fc836909612f560c4890f03012f4e3d48a3310052f460e381f713fd2f3e3028bca94070b445014bcd95e22b6c25a43af8a020eba5e5c777077a11ba5e4cba119e92f1e19080d294ab02ec52a4bbb91c211645dd4bc588f21f4a483c8e3046a241c117410f821e07cc2594bc3838212ca5ddc1d303762eec4704bc18c2e169a4b9c80512e61ffa5dfc87d0f5225b25dec5fd11b92eee2fb8a5b0bcd25b63eb896d0fb92ee62c0889d10dd2ede04981530c152ed604b81228f631ec4344c68914812ece41a866c963f111c3f78b1e9763189c2d748cf877a233a5d7c7a9113621ba19fc4590849095e12b83ad067d2eb614f820512610f8e35382db07c612d257ec89d10c5184e46f861315f92eae3be878311c607d414a4ba983ea01fc1578b248e9b12643a64ba7891e258c2494ba5879e123a53bc61b14ed2e0644e894096f729d41274b7184122ae249bc44f0a0e0f2c52c422b91c624dc1154b3191c6016c5b88359126f24dc1164ab1869a08b2511c77b0f0223ca4f6c9ed15611c465988a228cf719ec59887108e7327b439c48ef966223ba502c4091409246e568891a8deb2b4437a470188120efc3808b808def2b4437b4a1195a22842316c4090c5917ee20485fa935f10241df89ae8dd710241df86ea8baf0efc56884090bad2d561df84090e022dea34ac409077e1a5227cc409077e13e2127c409077e093a373c409077e1b9c5aa4a078016281a4e7c9ed139d062e4f6818a938f27b44e34a278cf6289a512c67b14491cbe598872e8e632cc46568730974719ec6704ba18cf63392220c441088a111a464c7811191028e05189ea817b02e405e8432973f13dc46e4b9d818e03242194b89842e0f0c3da495191ba25441db854f17112e6e157828c973312d4519865d10012e5e41b862a8c8b198c3224b958dfa1bfc2234b93863602840694b91913a247e43e891e971f23742978b8992da14a25c3c8e303ea) (q (ReplayFast.packedGroup 6 0x1bbc1e94c6f81e6330a15fc2bf18ed2fde2868c6e97ab32044724b9384322f524fdc0ed13f52d2669b88e08f5b1eb45fb456f87f615ba54dca9b11c524de3428936949f2e4c46f41f78afa1eb42708a4e839707dc0e5403f87a200fa19ecb4915dd094e129833c9a9713845e04d4984020a7c4984bc1883a2f024c5cd49096a28cc31c83851315352640784d51315351e2558a330806059a599c6170089246e599891a80eb016403a45f18ad617c26a1cb69136d338610b8ce08e03001425746758e0219d22b6c4e10ada16aa014c029100925963a689650f69350603487509a7f0f2429e4d3d9a0234546888ae1938e1ce45704d3b938e23b269cc8a7083a188427185a8934f269c3974d378876185c61d4d358b7a2da24e9c74d086e11ca4d8c621136123b60c58739129a274c33b88ed0cf10b0620b82c092c728f456384b488b7258c22d42dd85ba09d44e84c398cd230e2699c60d035934c6406865d10092e66112821704362e6234ec6170d3934163388d0497ef15b45fb4b55986230cc3748b549a5f198c5bc4d2d878a2e9a695c74d014d0ae615c846c9a1f18340c44d0d984a2fba5f9cbf300862da25c1cb830d2d204668688111a1d30ee2b585f90bd5267e48e874d133d2c5658a8b2a978718f45e1414f80ca053a5f7cc3b17dd129e2538a32836b03f407f8432833f067c0da4d2998ca31e21cdc77d0735349e0348b409a4b01744734d2380d2268a671c41119c534864e988ec859b0da41664d1f80ce245a666cc3b17de3192314c87d0c51058e0b1800517992fce5a08b4b17c22d4c6664b7f96fe19d256eca6114ea293438241bd838e06f2166c2cd15b915162a28bf287371e841cd4d1b87721a82583c8df0c2a2c1a631c65310fa0de2295c54b099214aa617cc6311bd2d266338c79185e2d246474bf789c22fda4e6c41905810a86150837c9397272c4e641cd841a073268cc6510fbd02ae0c080ab035920be492882e804f237c1e780269a17025c4f54cfb876e126c44549d799de33ea1e1c63b11be12d41e189d69a1306740c781889a071d344454cff91ba153c1db852899eb25d467a4cfb99ea247215cc2b908e119263ce891c87a719241e94a9b880e2a6a67cc47913d51e2e3cd878b0c3d33de47080ed16b52b860c589d315c133d610b821b19bd247647c891c99df085410c8cde99d70ff441746298ca618a2673cce713d533a610a821909962d72673c12d025133963288cbe99c7086c10c874d092a256c47c416396be058c5b04ce18e9a2e241e1896592ca125266fca33100a26a432e84db0969150613a82dd0a81337626d89a88737260c1dc8672871f0e6c1c74c878c7a0a325cdc2110df22e6a636ccdd0969314e3d08c86989f1b444ad86d4988b0f2c533456f8ade20ba5aac6e509692d360ce88c09693231c62d45a18b42167c3fd4ae1929a23b45704a4b99fa34046364a01940223b251dc9eb17f127b61068b0e8b0728ec4f643bf988a292c2c183be9437160c5258b4c939b31144e647019496160c38049af988a286a47dcc4511f51c165258583135d1bae52585830dd5175e622858314961c142eb4b339496160c5aa46959496160c34a44f9949613e2127ca4b049d01a62c180688dcf160c52586e6940f160c503400b8b06002c5998b48929b28ec4a648ed947623b25f7cc45189d2cbe2c18b2e9657160c5954063988a314a027c063009e2fba54dc77d1535337632e8a4912b61b4266dc6170e9a33664cf849099af110420d4cd58cce2012455c46d115611541464cd388761d3423b4cd189b2203c4c54aaf8b6e2aba022c43b0f2e2a7448e402f808a00bc15d4ccf80862d2a360c17d0c2e1b02115c881199608aa666cb6b166e268a665c87d00b6238a664c15f11e126de4db8674981f21fc6074cc7812e31d215bc2b707052c8e17282e904591a2e329868a926b24d460e4a3b9ab222a46ad491196b22442504ca3b141208a2590ca630c3617c20b3c47112aa11d20b1c16702c612ca2c1cb21164603ee07d858311c1331618e857a99870da42ba46cd879e1b32660cbc91a091a36346868f088d32fe40687dc8c072c443018bca9387270c48d404d80ce07ec0264cbd93ba27ba65dc80d12d932e632e86d0921b098c486826487d30f5c1f3897287b30f641f489728d9b1e7415788350cba25cc1f386cc996f20941834091812e024265ac7770f060a525bdca4b16f532ce1ea83e112e532c602e8470995f1e4c36b4cad974630a2655c8e30efa101c38f4ca98436085c32e8a3312e52f0e219806704b915d6162820d15b9087e10f82648ae715cc2ba84468d17238c3b887288a031a2c2804a8f883a1cf24c5c8011316200a17bc621151d07665e1883f09660bdc0ec4ca78cea2da45bf408d811a12ca652c0eb19e1328e57780ea8ceb1c1433a43bf8e0a0efa48dc70512351a5e3828696941f1c1450745d18e0a1742650c3790969327e4388b10945f10f43bb876c93db33f43388d05145e27b464ec6231a29326647081a10301265e21f8996992f1e4c457453f89ba14fa648c8e10a1625f2646c89d09c21292645c82507ba32261de88dc990f1f841e28a48990b1df41de846c9907220c37888669903077c19088fc95bf2db448885bd15bd2ec646081b9176131ee3d086730776260a63bc34b06ca083407c834498eb) (ReplayFast.packedGroup 6 0x16c241ec4c3107936fe440834d10d536f64128304996732cc33f4475911611d4237805d0f0608b26ddc0ed0172025c4fe4db994461a8260dc193069a03e460d4b298b0e2ca26dbc5010bd2111a6dac777153d36ce2b8889d0f491d0e3a18c5c960720d43fe47738b161dca345cb0316fd0f8e471877110fa208c34586ef07c536c632a890a884326a43fd8421105623ca6d7c655037e208c3ea41f183e215ea6d6c4e50ab136ae2668b1a8c7f1e8c22384250c7d36a643f8703175d25f64be88e09b4f185c2d4497d94c625f26d2c83706320c843fd84df11bd34ee26f8ac498f733f46798d011496345c69d4c418d062b425acc68318f52b7e59f8b5915bd087e41a8c40843b087410f4d35887e0a32269c1d109a52c0e5bd8a0516062c545a086e71a6a01a26d1c2d305a22a0a254c8dd09fe12a2298c3bd104614c240bc41f102d368630b8ace8e571df43954d9f91ca0c6c16789d48ce728cc25383c5091d0e663ea87dd073219ca352c6df0d4936761ba84469b370be46bf4d998f2e104c39e40db8efa036a6cbc8e5057a0b0c4fa8aa49aff27646bf4d958b8216fa6c9c8e5057a0c6c1844d5f9816357a667c6631481081e006820701d301544f440e196162c3446e855311be03a40704afd8b022bf25f9ca83053e07d414749b7907e241a426c8e101ee2d92422c89d082216ca33ac845109a26a2034cb7b140a2c0c58a86b500d22fcc59b86eb0cea333c4db4b8f87762e3a6c8c4530be111ae3be83bd08d5363e05f830694e7186c53942a1861e066c1504b198f462c626c6c4c718d5059631381648be3185c2f846518ca232ea6c5c6170b0230d26c4c74d12a506f610581bc8e831be43a04d8791f628725bec013002a0b645be4d858efa208c32983bd129d12be04e84b283e712bc0f9857a9b072a0c1474d8195d6159c25a4d7994b635e26adc4c9101e224a556c19d15592f662af84fa8273220c09c43e38ca621f46ad83e3076a1fbc5ec4bed8efa2fb2628c88d18a1340e21d85fd1376340a056c0a1149e02b406b4d038bfa340a628c82318a10ade1b682b681df123c1a184a6812303bc0484d7f88661d240484d7d8efa0ef44a74c358bfa30d2462c82309861ecc4624c198b023062305c60b024a017464240e181c212ca60fc577183d01ce0398120970b17f421d84e8812b025404d8b849af713dc47e4b6988a62da2185c82506152da62b58617147d14de0618b6882cb139429b80d282c305940b084b29af3130c2934d779a3a271a6bac6c50d8620026b9c4c9101e1f626b8c40d153130ce264874c811703ec07c85ee8097022c02544a79012202c25345e786c60ada2b9c5f70ae6179a284c6170a1130c605d80fd0142342a25ec4d509792df61908b7d0c562da605d843295970abc14b40dd81ba038c2594a158aee17dc2f641479466051a4f0c6df1595266e3db864492d321a44cd88648bdb179c4b485ec8dd31ea44f046e5983a286450a8c3118661ba461486e517462f344bacb690d2d200640289751001352e53183cc98af229c6a549f1974627c205bc15b016d134e26984bf18ad35be1d58446899708542658c6a9adb0ee424d846e9ad7185c48e4d6985360aa41494d678c1a11ba655cad70319263e4c78caa9acb30f40314d6394c229d456e8a4d1ac3270c2de891a8e0b246c38285bd13852efe5df88de9ab7194c34f4d479a8e1f72566c7a915991ef63de869e83b7169c6ad85ae837b076c0de4d5f983a223c4e54acd913a237c271893f15122b346adc34f1ab50ece3be83b3129d338667084b49abb16044334d5b900612941cf84b49ab3079416383049aaf2b5c3a54355879e2f8a150c35505413556461845e964f0a6c5934d538d0e0c126a8c56b0b2a16c26a7c43f0c1a059a6a6cb2d113134fe20b848a999303cc5ee47a78f2e1e9a394c3cf0685111666488d0879b0f34222437986f20f8c394438f871e16ba69bc21519c1117e229845e9a431e8452483c50fc11cbe647872e919723845fc88ca867b0cf43974d1391be186c69f4cf58f262de266acbfb185133263308a6298ef31dc46f43eb87d6122a661c8df0c2a14341e48502958b298c562468994861a242234c819466290c401474190fa2e2a1c9ca33096a0e4c3eb472b88061d043954565869a07e42b244c5888e290c26287d498ef298c22383cd0c2a140a635c56b155e167225dc4bf097531a627184a498c722745cc861719de247237dc89b19a919be33786fa9883138c6204b9999ea2e622a0c54109692f865f08b7e988f093c35a49f198521ce661e8b2a8cf30d3402d81268cef0f3c3108a0c85f733cc6808d17138e062c33b86791a421ce46888d1305f633b44f84c45981627225c5c7a91715310645386670ff92fce59b8b3f0ea22fca5d5cc7f192527264e4888f17dd23b668888ec92372cdc37589c3199e246a4cecb5f16c226746644483855e120a360c45501f61b025c2c01500263102417c1d7037620ba512c7771755284634284391889283e47080f9182d1bde0fe8585188d0b0e16180f5144917462e886f6935f283c508494d8ba2284233bc94d0ced19be4a6866e80c7018c4d74b2f80c631aa595c06318d117ee2fd8b2e8d2f2e1434b4b17962e2caa166c0f3059930ee61d88e08c5318a4471469d8d3a2382295c52b11b91bbe63188e287a7))) (q (q (ReplayFast.packedGroup 6 0x2b540ae84b295872b0c315484191c60d244204af591c6015c6e349f9930a1a8216fc343091e0b7c25a47ad899a2df22b9c70b0e1a238452d85728f0b0af44ea471f8f3a1e4c149436b86d62bd438f459d8f2e14222bcc3650f0914662d7834f0b4d13d647280bf17a911ae23c88d8880b08044fc438180fe021454a428f91ca259c41187a910fe133432987df051e1e0c37e829f080e1c7c4a783b507762e542bc8a330702167428c87ac851f181437e86ff051e12dc20288df154e20d45df428f90461ea443f84cd0ca61f7c2038d3b1046194c203846b0df2084441186530dfe1e7c3438b2d051e17a403e840511bd11ae235877d09e934ee40686fd0af22abc2ce4405880a1be44b388e1017e01fc14881e51a072b5c60b440590461ea443f84cd0ca61f7c2028a3307761df44a74967952a1814203896708d5101626685f710fe101410d821318d51c9e46e83bd0e4d01d60dd840d00e933d647281e3152131b651e8ac70c6a31b2673c8e503c618aa484c0f912112f9e2c08be6999f065c1be4cc992da2372655c7930d0628ba460c6270c2a230264bc825106e0c22520c8a909c616a2330c661148131ee34383f8985b20946cf4b47904636aa56ac317063e23c2537c6df0fc1120e0ef8482942b08440fa8b9111c5283636f8ad4938317842ed84508daf379c25a445988b20602347c82b193d169647181f50ee511663138a0c8747136c403428b81d6231c64742518d1e2d1c3b582510796296446e425185162d1c3b588b7117a116447087030f1a2394347825101960e8a289c1f516490e8e33386cb03be1b5c36c86df0dba1b6c44d85a50746144c40784db100d169625a837f9b32104c1bf849287471b2c1908a6f11be13641d189c113690a2e5a3876b116e22f422c88e10f1a239444d84b7106e20d441588df017e28541288c2d051602045cb85130e422e8463d889b0b4931ee3d28c9f174d30b622c878d11ca2d1c3b58a1504a231ea2d2c2a7185a16944d44c7b91c220d446f80bf083a122c31382ee942b0f2c50a4b478e061e343bb868f03a6074458e876c88b3230c38184590eee2d1a618c1bf1afd01d62838a5880cb019403a4bc382fa05c40934b8589ca02942d34b7d91ba296c2934b098f422c2425a4b398c2a24f2594c8e506360b3c1844b199b0a237252bca571a1529ce46f83cf106a221245ac90d04c6107c30b88b491d720c44754a678f26310252fc3fb02cd23ae3cd88ea8707237c18d8b3885fb3754353415782ae0bf21b9c2b107050bf617e83729437286c46e4a158d0a299a4e6c3bd0bfa11da4cdc7a10fc107b63ce81ed11a1264e30685f903590e662fd8ae50c590c46412831085b70b6c1cc4927924e339a4c8c07f195512be25788de92fb074469d49419a062372432c2cf19911a560e88b188d171a5434540ad815a237a265c2250995205e078897c8d3717f434d47739b92238a216c42d1b29081e07f82068ecf1eac66747579b1e23923a4cb7d11c91cc650a88e08de710ec5394095801e02522f6cb8511c10b5616a8c30879b14341e6445f9ab2239217dc2fb18f51146435899310c90a1e285877285071c34594409185920242130c5ed11c1094e37e899a84471bcc4e6401d8f061d5a00bc01d002e038208fc021003e038208cc8e50232237c14581e503ce088c0f381e50e92047a111c8e102022aea08fc11f09ce1a1c4618793044610945174223926e237208fc28b0d0e27d403388c30f26114c568899111c50466145868711ca07940f3845f0202046446183cf0f26114c40b8ad111c6046c273899113e9046e4618bf71be5046622f88e503be079c0f28283050e0a2c34387a702320da447281df03ce079422f810105060a1c14586870236077c0f381e505061a1c16c8bc30cd233d208dc34502362e74033810304c20174111870e823704040c08627079e1e4c5bc86690cc62f0c39884e7163904661e7879316f219a433181190c4e046c0808abb106a0f3c3c98b790cc60464313811f1152297c22684510ece1dac129894094bf0d0c629848d11b9047e3c98c97110a2c741a1411b978609742738b1d14bd0466080818113ca2e7446e860d0972019c0818db7122e047c08d811911c610f4305497d80ce264222fc7a90d0e117c3858cce88bf2384461845f0e1a352c4be445f91c21a1c461877708bd352e3438d4b128937ce2128a2e9be31ea443f8a8a905b126424d84e317a620b44198b1092a712644a94def8a6e0fe2673c16b02ea339a64fc877193d373602d8dd0811b03646e6808c9bdb1a1c6de4de589320d042494ac58e9a37923a2c7450f1201da268c4d1097e2b126f5c9f518a937a63a684748d37183467b46998d361e8434c837099930d9c6644de789922d726f2c7330e6e124a6f1c74d096a104c2494de18aee21fc4354ddf93ea26926eec3d507ae1a8a6edcbdf0102020c5fc89d913fd376646e84c1169d375e54f84b49bab25543514cab832632aa6e9c6250c22288a6e8c8e3069a080411644af8152036401d84ae9b9f19541194dcd81b200b40694dcb8bf211bc23883b9080228ca6e4c0591b8f09bc1184bbb91ba17f427f8950948b133443f8a448ae723844618577177615ca60cc8c30e0630644cc8b669b8b15dc43f8866981330242194d5d913a35726e1c4cd10fe1f6a6e0cac10ad6) (ReplayFast.packedGroup 6 0x240453183c90e7e1d54294849919520e4a29dc86d10c6176c1e7852991be34dc44d873f0eaa126451989730cbe12d466885551066327a23ec3d1106e14ec06944278fba25bc3ec44218cbe2b121d5c7370e6612421d0c7970ce61bea199c05d1ba1057e24d83b908e902d64548332805702d40158432805300a447282c705922fe2014c0290d0e05fc0be815f0bba17842ec85cf142223945ef88dd077a025c47589eb09ca0eac41a882b192e237c4dd85290a2227f444e85590a3216bc4d687a10742109c6dc43ab93d6139427382f50a2227f444e85590b4e16bc3d183ab088d0bd660088de82bf1084014817f02fa115446e893711ca2f7c273809713d6139423e8825192e275417a815f0aee29dc46f89fd113a15646b7415f82fa05fc01488dd11ca2f7c22a807f0842025c4f5847d104a275417a8827103e325c272893709ce2e5447185fd02e2331c2c0805d0de6059c46f802302be35ba23ec17d02fe00a446e88e517be115403f8421012e27ac272893709ce2e5447183bd0bfa1a1c0b8847d13d6139449b84e70aee29dc46f89fd113a15642cb8447120a0e9c17e447d998e16041ac805d0de604a40b388df0932126c4fe815f0b2e111c2e2898c884300a42cd842108f9166e0ef88e48b2f185c44e85ae884301fc014856b010200ac0bf817d08aa165c68584e50842166c2ca8969115a227430b85ae884317e40b3849d093e10822cbc029010227d4472442191ba342c27284e711d620a437989370f02237c0af82c3113a111c3d1866308422ee223ec07f010200a40be845502e216042e5847d0bfa237223ec581010200a4015817f02fa11f42f888e503ca35fc46f86f311b911f61ac858100fe00a4343817f02fa11540b8859711be168468580971b76227466384e50252017430b8ce302ce169c4a0847d08f6266a2e5c8e30e4a199404b85ca8ccb048c02e86650bfa2372392c881069625a2332cc8511b917c61fa88df02be172e4fa88e48b4302044fa88e48b2f1d9c590458d8802059a2a8c8370611153620084b48a8b237452d853d904613345a744af87a20f3c52744a5869215e21fbc6650ffd0eae33185a087531c2454b42ab941212ba0a5c34903f20da41a24117837e06f206dc2af144900ce47181f514e100a6014817f11ba01fc1de85fd01b6238c0be8081010636f4182845502e224dc15581170296059c24d84990066365c46f86f309fe0fdc4a2403391ba01fc2fe817f08aa05c40be80db11c60c1404183bd0556045c0a581670f021dec01488fd106e36f4019858d075605f406d88e302fe020c08b878311ca057c1048cb511c62fe46ed81bf0476242a019c4990936237449b83bd0bfa1e8c1d48447128a23ac24e88dd0bfa141431884bd00661d321fbc9bb13190eae37988de8753198c191898c82bf36ec44e8dad1a15052e1ac805d08d2048c66382e7041211d208bc0db11c60aac1ac817f11ba01fc1de85fd01062394182830f11fa045c6de817d02e224544a7805d0caa04ac0918cc708f211ac5fc82090a4e237c000822d045e17542ed831f14b60a640a5832f0af62b540af85b0855723740bf8937005201fc1de85fd11fa20dc6de84550aee1bcc46f8aa503da0aac0bf8dbd03da036c471802911ba24dc2bb86f311be2a940fa83bd0bfa23f441b88e5075226ec4d589490baa26d44df86691b76376a1d4c3a90baa05fc06d817d11ba00a42bb86f311be23f441b88e5196a0eac04b857707ed0eae3c188e317f2376c0df823b12150ea646e80290bfa11542f842ab922a253c24283fb135625241d4844683db23742828dd8805305fc46e807f077a17f406d88e302fa23f441b8dbd11ca11542f085d90a4e26ec23c8d3b075637642428cb503da2a942f0817f1b7a0eac6ec88dd055624dc0be80db11fa20dc47189810bfa0ef44dd852708f234ec2ec88bf1172239422a8cb50ef61e741fb807f17f2376c0008669088e23441fd87e502ce1c94550874d10a2215c01441ed91be0f3c0f6853d0cd213944f58dda890b24dc1de85fd151a24546b683fb131a111a1fbc9eb1472139444e8a3d0ab235321d5c8dd02fe05f406d88fd106e01fc47185e10bfa0ef46de89bb0a4e11e469d85d9117e22e4472845502e231d402e846d02ce1e0c65a877b093a1d341d58aa5006613946858bf91bb606fc11d890a875720dc0bf817d11be0f3c0f6853d0cd213946858dda855705f40bf80db11fa237403f88e31302178446185fd077a36f429384791a7614a445f88b911ca0c14187811708aa05c4548831d0556237c2a8854d0b96178403f88dd0bfa05fc6de8a9111be33fc46b817d01b623f441b88e3077a26ec29384790bb2239422a8dd9090a214442b859713d6139468983ab094a1514223874d07ee059a2cbc08101062f42242c5e102fe36f403f88dd0bfa0ef42948a9111be15440be80db11fa20dc04188e31302149c69d85d9117202044728bd108f20ef42fe89eb09ca344c2a382af144a22ac159848507f6165c0118da70f462f5c43345cb98ea0d6402e812908da059c2bd8a230046172c4d94d3b83ea238a5dfc3bd0a4d25062e28a7a915b083416640db80fe05fc6de88dd0bfa0ef406d877d1afa22b43268a5b1281150620c8617114e15fc56c4161954615020aec447165a0f320adc16102ba05840ad8ad482bb)) (q (ReplayFast.packedGroup 6 0xa40bf84550b9e10ac45c88e500fe077c183882502462894132412391c607d409142659ada087643e86531a8d048e0bf88e51186077c18381610f3a0a540db82650f06209403f85cf0bc200a40be817108aa238c10e82211ada14a4091847907411cde39b817f11ca163c18c862a8e6f2e844724733853e360a392ca13142e24d461446b5906a30da2dfc79d0f2608342f8449796f61ad2216c41d0f2e125a01ac6dd0db610b401a85be8cc31ddc34186fa8b6f16dc48286608df72bc456d86648d631a1c4cd46658f42198668d8b048cbf193c40684268cb71a9436f83b913f117c64fa86e28bbb312469f844688532e0c07c8b748847238c114890687db10a41f6842311e513460e881d503fa162c26845db906e2b0a2ecc8e3186220722e5c05313d10e361c6839d1351163e0ef88e4891f1d344e244218d6235d43e182fc87b703ec2c0818887ab1a0c6aa42f5906e0bd21c2cb5716d90d0e60e888f1a1907a626487a082c310842c788e50b962e842ec85db106e172c47284210b1e2e840bf83ab0bb2176c18d8a6308aa186c1e78343091e07a401485dd02c222bc1ea83db1bda0e143d9815c870b1f641c2815c8bb705fc2ed862a8bbb298c5d0861b05ea2a942edcbdf09ce05722ecc421082e24a22e5c89d084211540f483cf0c3626245c4834317a6136432e87b48b1f198c0f4422b90fa08aa210c1e90cc619742c785810f5211542e585e10bb235ac09f8421082e284422345cb83d2198c32e858f0b0211546b58617027e105c2cd88dc8b4319746b545118a2223922cdca5b1b15163e22a817702fe07a42c788dc8b2f1c842b2458f8f522624472865d18c6185c6b587e90ff2228c1c184c9079213ec1e885a3091514463908abc88ef2e841d542f3880e11da0f4c45503d20bcc3d7883509c61442179c8e503d22e8446f87af005205fc0bb8455113a185c4758c6309aa20ac17987ff08fa136c5d38d6b193e193c66444458e9a11122bec1df01b5157e4408ccb045915561cb88f310e221ba179c7af09ca0bcc3ff453b91f214e65198800899f185c24744af86ca2f6a0f4c1e9095e237c41a83cf11a1102e23c8bc513321f620f4c8e502fe077c315831911ca05fc2c4882503be18ac29c84af11be07a425788df0c3612bc34187770f62230c46f84550eda1c345318a73023507a60f487a9036e1154273858b0a16108426f8da517f226d44548a85101a14ea0f4ccc3005212bc46f855508aa186c5c482af144a102c26781f5052a07a40db81f5055e00a40be8171121a08842a084550c360f3c3da4555901e13644da45418f52193c31c8cbf08f231ca267c7a911c621f43298ce5172a133c650453b883e34aa29cc17f03be0e22257cabd095d053645484e5029a1562288c89d0c2e135440344af82fe05dc22a861711f214ec46e85fd08aa185c47c88e502fe05f40bb8aa506361a1c5ef8309014214442578825077a11e4369852511b214e43d0453b897e22743d484d5172e1ffc34384e509b611f44cd45398792036226ac80d09a914a66f8849908891356407891c897f1ea4631445191ee21dc46443fd878a29ba1f4c3fd08190f6632f83d907d218ba222c5f90b190f9e1f382fc836f11542c0889f036e05dc0bf89970b3a0f4446f8617083a2e14069831b11c90e865df88dc836f1ea422283a1113e16040bf817708aa2f0417b84e511be06dc32f880108fa1672222c80d036d0a1614286d487430e840dbc1b716650e8644f865b0436085c0bf817708aa265c2ce88df07a223944518b630f5220341d0442f8f5234c21d5c8e506320eaa1fbc8e503be22821d5c1df0c550a1e30b841d15b106de47281b702ee11544cb859d07a20f2c1d5857d17ca00045fc8a4f09b60a1a1d5c41d0c2e229c56c4287901e15044538a4307ee111a0dbc451050e06dc0bf84bf010223943cb83cf0c3624a420c84d5154a18ac4b5884306321112143c1b7085e237c333880f02fe05dc22a899910ee21c444d86fb0ffe15441c682870baa0eaa217c667114e10ba228c451097e06dc014817f01021e5c49484190c360f3c47284d5154a36f44b58aa3102614342858b1e89ab239434389f517ee139c22387ef1202198225fc1b702fe05f40bb88df154a23941c1831b07920c24412808113ea028c23c8bbd097723741de852488a305fc01481b7101e086410a889b0f522d8c37d838b192e2d72217c4d91605108626a84ba836f23940db82d705b22fe21e4c55f11b90e8640284e508f90e4e1e884e50a722f1a0dbc8e5036e1ebc0bf817708aa0e4c2ec88b9117e2e841d04047808e023409443ab904a0e2c2c743a191361e5c1438a9d086210bc1d08b3509ca11f4153439391ca06dc3d7817f02ee11545d0839310ee21c430b828687272704228886d1422162c480428791361e5c33388eb153a19cc1d087ff10561394588847d0e7d06de0db85d90bc223945d088df0f5e115444d88b9117e020c0408721050e0eac26c8393034a0f3c29443ab91be23945d087af17650e4e44d890107921cfc4b2842109560fa41ec8cb2850f06dc2ec85e114e506de4728ba111be1ebc22a839303a2075426f808301021c8430d889b050e162c5fa84bf08a2218c3a687c5075606da1c9c8e51742237c3d7802908aa020c04087210c36226c29d88df0c3634dc44d87070e12) (ReplayFast.packedGroup 6 0x9843af81b3019623120d9c75f04c21d7427388dd10aa218437c82110f0a0a4c14688c511ca079c0f289f50a660b2c162878309fa13dc1c388df015606040d68627034e18340d988750dd227a41de829b1a490b2e16582610df208443c2828d11ba23940f381e50a661d7446282c505261d7c05f8187015606040d981a70dd21d7c13086f904221e14146868711ba23940f381e50a6602fc0c08627030e183455d875d118a0a4c3c181d110c20ef414d88e70e2e100c35282bf137e2b22165c6b511bd032e03f80f90106139c5fc8081010a0b2c15f82cd09c21f0c3d587fb0cd21df406584f711ca117c5ef871b0e29032e1de8c8d097a1a541db874d0c4e23940658d0f11150ede64687fb03b624741db8cfb0d721aa429189828f87237c55386b48f5720dc5498bdf11c91e163ae88dd11ca1e1416288c48f0b1d743c2875f11ba13f446f84f704c203e40d6819501560ac41548211118a1ba647283470dd11e16430885f11ba1d7448184e10eb91d7e37f86fd11ba296c42d8d8a84c32374430885b0dfe1bf44708a5b0bfa09823aec6ff165a1d72375c6eb1ac11d765f688dc8e9f20dc18d8520840f004c10344df89be2eca39fc8f711e620ac36a4147828e2ada39bc20d161d1c6e32a8c0886ef1e0c3ae829286830d041bb85ac8e2b2094644894e8dd32b5458083088d8f237c41a8c768d8b094c223467f8f4200d453d40cb817e032c326c6b511bd026e22988c314cd024e049809b05b227aa322c2af0c6517fe47181f9136d17d66388aee8bcf08342bc458f904a1a9a2c3c77d13ce00722a1c87f0f5237c425a898517250f4e3d583d3075a1912142c2850d95140e470843b0bc90dc61de8370895f15ac30b8a3c80cb05541378064890332d415944738d061c2c3b3447186361e12226c05b18e90a3e2b8828f172110ae2718b0288430d341678344808f06ac02343e19386005c2b3816287b7288c54f43558c4213742c94337889a105c1aa43298b0e33aa131c8a7151d08e640487ea8413226c6e241a587c20dd20c1c823156d028634381df04c6237c19b82bd0142060c47080bf1a42325c1cd418381420cdc34381df0f420f6c19482390fc20f1469084b51312193433f88dd0d0e2b2438a871b034a0d9453585748143028400981e711c6082419b82bd0d0e077c3d0826311be08e43f081830d0e077c13188df085602fc210442b8842237427b86170bd9060e47080bf078a348425a89890aa201540c188e3125e09c433f86550159108634381df0f421f8421083c5096910860508337057a1a1c0ef87a1042e29242a88c9705fa004c0f388e304121a1c32a80ad03071e0c64540ad91c601540c140a18d0e077c3d087e107961a1c0ef826311be27d405081e50a6e0cdc0f380ad01f6295a056c33708421a1c0ef826311be079429b82bd192e1e8417e88dd077a1a1c0ef826311be079429b8337057a108464b87a10d421e0c4c186550aa20c6c3f083d113ea028406b81490fea02b452784e707b610ac20b8647088d10ae471830f0c4e07d42d3813b035612b411482e30469108634381df1a410f6e3f987f70da90cde19b868703be1e8419487e1078a12d431c882311b90e56327867f0e9e09c447143378d0e077c3d087e1078a077c34387a1066e0ca425a864f197623721c4c4c312da191c22343378d0e1e843e787cb05f90ca63f887ed0da9098e3d087e1106a0f1c52442398fd21f8c36a422780562b2a10ec2cf0439072e0f281ca8443162c30d8c34843b03e409b41c392be11ca0bfc8231ab505de61789710a8505c646e81d30376208c1da8b7c826f07e425741238de2307a05ac90911c102ce56b89bc811b18841e7879314d101ae56f8b8280c31e0c498402b91ca05fc01581df00c20e24035861b00fe058446e84ff0f3a289415984810a0501ae0158abc80c300ac55e88de80932a7c29440478652179a015c02b008e058439b889d005620dc27186c30ff9011e46f832111c900ae040817f0056209447281df060d00ae046858f17521ebc39b8161005617fc2fa878b1ae900ae0b0879d144a05fc024802b038602cc014873702fa05c40bb84551ada14a447287af01062fe4390806b00c2011a046c049005602cc4718bf911ca0b64374404787b622744358dbf10e221dc6398047105a32c2024c02b01661ebc5fc806b00c222740bf88c311ca077c65b807f1172058421585cf0bc2070c334873700521e740be817102ee11545128d6d043a14a447181f5052a0124406854112e6089c023404991ba0e8461982b280571ebc39b81610f3a05fc22a81231152098c11c842100fe185c01585cf11ca077c14a8cb70f060e52015c4210c2e048c131823902e205fc0bb83db066e22a43d781610f3a05f46f0882110d602d4471804904d600ac0308c730442163c14a402b97f200ac000829508e208840a68417178604dc49f808c88e3166c46e4421824622a40b8817f02ee0f6c19b87af1186218c3af816084c7048c19b87af02e205fc0bb83db0e6e05843ce81b708aa28541318617116a107c27284e301a60f444ab8495093628cc6ba4395917210ac36386c30d8a1af4402880f0956125423883410cc9048e04181230e6e05840bf817102ee0e543d788e50e420f6c44e886b0d7a10821cac8e503be32da132c61f0729048e0b0879d0f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x338c24c84930c4e189430886b3149e0992096c10d01760b6405c821110c20e9c427885b113a1edc15482b1026a23744118131021605ac096810d0176074c05c813510b604c4085816b05b2032c4718211075a213c44e87b70cc600040eb843b02ae09ec6718a3302de0e242a882e5080a0ba40ba412d957602ac0d681a30a32065427286e90259068e05c885b0262042c08680bb05b2032c47181d304220eb442787b70cc6075c519816f0712154418786e882eb08f411a416f9046227462786d919be0d4436b416b8c4e185c0c0415781760b640098def172e275a09ac0bb05b2004c1d6885b113a1edc3318001050237bc5cb880119de34c4404880b11ba04c404286491ba63052098c8e108761792096ccf90fa904360868135025a0b3c1298bdd11c5043608688e1087603ec46f8835079e186c3db8663113a138c4e88807073a1a0462787a1082221141bd8cd8821b237c000813502ae042c0868bf913ea174c0984157825a0b3c05c80cb17ba238a09ac365025904c61e788350cc62342097c89d129504b646f866302532274215408f8c2e2c4a039c08f00e5049632383fe822f13dc46e411588761ed2074c77d0c51028e3fb88e080c735940328062813710ec12f88df0de62372033c7390f8a019649a8c248047019c0fd80e8801323740048d8511c5002605189610012347c5ce835901da157c0fa809b055e077c16489d917f2215c47482970f7610f43c1829d05320ef45e5846d094201740328307063a0c542bd8125024e0264606883f0045028e04d89611a3e2e742c4402389660d7c0ab40098abe07d44b082af03be181401187af057a0b245fc88e9052e1e0c1de80a313b22e7425b843d0ede2f2c1fd8115077a13cc2f48839084a103422386590e9a1364004881f102a1a7c1d289b4822b13d446f40238abe18144b0809b03be036c1de8305173a040c02e88e68013136401188030012206458840a382060174473409b83be250c412830f11ba026c041808500fe020406d811512c207d45e88b9d0202045c1c08829153e0174200812911ba18141de8839184211e426389eb014612d4272832b049626d2094c8df0642068451c82b705560b8c173822e822f026c041811512c204040408b9d17a2237403f83bd03be036c0428029061e0c344a182af06b2025c49381890c1a063c473846f0c560174250831d024a15ec0f882290575045604d88dd03be0c3c1868825128603b408a8117025205bc09681df01b6250c0de86550e2904b65fc81351a1504a607681df0136036c0408029128606245ce81bd0caa1c5208bc8dd0136238c1c080ed010a250c09481bd05ce0b8442181168253077c4a18825061a0c3c46e809b11c60e0408a802901da02140408bf9173a025c0c4860d05ca182a08ac8e3070203b406d8627034205d40b588df107204a40ba81a301da0ef404182af025a04bc098857b1a1618f45fc81c7037a099c32a81150d3e1a0c14a4129822e06f45fc8d0b09ca0f3c2a3411785ce0b84094409b855e077c04d88e91632238a04dc1df01361de43b889e71595026e46e8825055e077c076809b077a2c64471896103ea0d6468f8b9d052e1eec14c88e700ba13d446f88d90b320c3c1868825128611ac3158cc50249026e076855f11c6045c04d8c16822f250c55e88df11ba0abc0ef85c3051a1aa43c18b9f079e20d43418613126621ac3418835104a250c0ef8117037a238c32a8b9b0b1e0de436e86db10f221cc1cb885e90d72e74081805d05f2237421e8c8b1b11217e00488f290af032400c4855820a2f5a421c60d0c1500b646f80bf167600b457c483391ba208c1d0453f8a1614fa416c8e513ea0fe238bc717162a2c5c4908496817b02f40c98a5c904f12d45198d1885770a6415d481d8c9e32ea155c2ab11bd204e6a08ca70ece010c3f547fd853e20723c3cae5049d0aae137826b05551dbe14f878310511db63c3876f0ed918de31b839710d51fe657287228fef17f449e47f3947e18aa22fc1f906ca06d421041f391ba208c22f41f183e207ca3f8c36701e610823f6c6050e4d117e1da845e89f7171427d47eb9696348a3f4c3bd0eee1a823f2c8e108a60bc23eecb5312e9093e1278b15162e248462345b98b72238a3e5cae50e3516e6329888d131e2a6a035ca0700d515563d485548b6f16e42db47c5987e2caa3e1cc3f165d018e61f80628f6730f459747ad97f630aa392cba30e491e165d18c2a8d2f2dac34b476796d62dfa1ccc3991685002e1cc800a8bf717ec5a1475f8bf62d123aec5fb00151d4650d87508e47286c4d1471b94362d0238bcb7b0e451ad65bd8a04849f093c39146a98b862b2a110c50504410e261c487d68d2b07f44be44d38b0a134a26fc7b909bd024e05d8092811b10f4046455f83be2ea20bbc17711bd11c623888e485eb0c6c17a44a590fa157a1a8c1f90949055e1a881568ba3083450a407583a201d21b4c36914810ca637f832889a31ecc268457f882e15fc4fb40b98d021d9a04ac0b901290f3634283cc8a471a0c59e44fd8f52357222fc8dd0bee1eb220dc7a91b65100e384841a80d724ac03585d0876f093c5024385969616f41c242cd8ad6075428284c10d290b2e4808b668537361446e426191be142c46f861b14e506ce22d8c6c8197237442a885f10c21bfc37e82110eba) (q (ReplayFast.packedGroup 6 0x37041f5849485831bfc160454395de3292120c2410a8514ee471829f00b62a1c29d45438c6601e42f842098f52082229dc8e300b6373c5a34533911e1ce2296cb231b2514a644e829687670a6c51f83b311c5132e5728716895b18ac65b88fd0f5e197a251cc6101c112460fb8360890b357c4ee447b91c631744638cbc888b230c398440f904a2ca21eac4ad13e90ece22a8d4886ef128c2484253842a08946c641bd929212d20b0c43b02c2002c30b88e5059e1df40de8577147e0eac1fc8b2914d620941b28883019602142ba8df10ca6103c1d984c482c310ec00588e511c615ac30b8a3f07f2079c0f2845e801710ec0058253079623742bb800b0efa101c4e6847b11b60b34223400b8876002a00dc7a90889002e1e2895b0aee185c2fc88dd0036185c2bb88dd11ca256c51f816111ca002c471829f03ea0ddc03c807d0bb10dde2fc861711ca15dc1e588dd07aa002c47181f5157207940f38d9a82c30584257857710760ef41e286870305058647e8837097d006e43f8823099a0ddc6f8400b8bf215dc30b895b001605842f588b9078a2374475887f0f52208c26684bb090a23741de8219129215742ad838d00361dec1cb401b8036278a242c39d096a19cc03bc64f0fbd002e1e288dd08d6185c2bb83bd12b6132c62e888f11c623942fc861700ee15dc1e588dd07aa0e0460e83cf15f6002c572862d14c21c5c3af892b1816293453a871b122226bc50c88fb193634746a288c70a52141424285e1113a0a5a242cb75170632b439c8a1f0a5a23742828a4d15ca29840fa868b161a2bac28b8091102e377c242452d982630945f78c6518fe324c3d48c030cf6160c07584450be914a62fc8274899720ec25785a10f5214ec35f818288d7208c2944445920208221ffcb2d0662111a1eac27b0a0a190a1c0c2af07010e5644e8c6c8703077c4744077887601dc1e28381095e0ffc3d084b50c9e0e5434382fd104623721cac4af096a17e425087a9088a2e6203bc3c5070212bc51983ff0f4212d432e83950c9e185c471895b0bf22394250856b03f20d2416283d500ee1b546a982e90e2a1e0c11a44458cbe209453f43ff8c2e0e042b5883a87bf0ef40c1407792b60f2c418882b0d7e0ffc64b855107be19040f68c8b00ee111c3c084171b810e0647183810f5e15921c0c3c5099623742358823099a1e0c43f865f11c60e0454587d5088a19546e6446b88d621fa291c3fb0a89132e47288e301e62f5a254ca8d196e2a2a250c11704e911ae2fc88dd077a208c266881d070209cc2a68cd280c31ddc03043ff8d7e325c17e4281842a0a021eac38911c90eb63e087c705f90e9e34389a5129d0e8e4538ac6873b086c2224389887628fc5ea4381842a086454543798eee23742a281ed0c8e35c219ccaaf06710dde52888fe86c3109443f8b8a86bf15dc4618da886b71c14622433991fe12d2195cbef0f850c762fc88b910f6232218ac77b0db61a8209cc8e30de204e20feccd503f90bce60982f2860f293438d427d9a4e3502139c27d04e61492182c8091446372a179c7ad00cd0b960e5853685c70e1c3a7414b899a21fc41184cb156e086c63541098212052a170c9bb017509d646e84cd106506f613a827303790aee41187e8852f1ea46f04285842a0864140c2250a8509ee3bb842507a90496340812481731c0c05c4267841a0a52132c821019621ba0fec97b0f8907ee0218ca683e30d841ad88f083d32374411852d15fe2e3c25a41d78cc60a120eac05b156104e609c88e283a717e452f41d1870a2cdc56f41c791ca077c3a441bd8bf20bca0d1c1d503a2290c34a41758f9a1f44353416f91861f920acc92f0f062ff20abc7fd11c504c609888dc826b13fc58341318bee12a2086c8251b25042e68589f481770dc40ac40b98eee148a042c0b904220eb41d3885b010a02ec36f8001078a1f840858bf902ad042e09888dc8177021405c885b021a000405d816f021623845fc81350c4e0bba0b7c10d0172216c05d83ad074e213c519889d0f6e198c0b784db0ffe30b43ef84c911b905be3d088dd10460bf20abc01d0d4904d605c83ad0cc6000442d83a710c2043405d810b1196055c4708bf9082220c446e8823026a05ac0d685b10c1a17042e3845105f9055e62788e117f2104444e85b10b82171c07c81ad11ba183460a882308a2161c4664135867214cc0f38b968217104410d82190876336a05dc0bf02622372042c08512b604d4042810d01760b6405c83ad074e042c33186d1192e0bf2085c6db0dba1abc00780b90196238c10883ad109e1edc33180010f36055c08588dd02de3054208801d0f0210fc613845f04c9055e44e88e10876185c671845f19bd04d608680bb05b202e41d683a70cc61b7c09a86df075a0e9c13986a31046237209ac6d1192e0bf2096c6191875021608680bb05b202e41d683a70cc6021436f82850da6325c0ba4085801e02e406588e30f6e198c0008085106a117c0974085825a04d41e888dd021a02ec16c80b904220eb41d3884f10b622743db86630262055c24c8c15174e02141bb4135817204b409a88dc82eb09cc35141579466055c64b87df05fa07a446e4157874629220a3c51916c504d606588e3075a0e9c427885b0f6e198c0e981fd104604c460a83bd05fa1e0c3bd87810dba19f404281470822) (ReplayFast.packedGroup 6 0x133443f843b08d62d1c1ce88230fae0c741de804905021e84404880b0d22119c3f04009823223940048075018a00a4163804d017901d647280c500120a9408c82c9058e00a446e85770f5e02fc44e807511ba0b3408c88e5058a17dc3d788c315fa1c34385833f14b62f9a03ac02b17e618cc0fa829f0d0e0bfc4fa879d05620ff402986170582258c49786d90d9a282411f83530b960f440b980d48013239408c82c9058e250c062802911ba15dc3d780bf001604b4004807503ea24dc080876f0f0601741fd82b3020627d41468a7f0f3a234432e86630e9a111c52d84bc82030a440f389f50202008a03ac8dd02322394162800b018a04b4004879308921a0c03a82e50fc104b600580c5005223742bb88e5113a0b34096802b03ea0ef4257843b0c2e24dc41d863506a61dbc3c183fb153e0ffa1a9c2910e3e0d4a096c8dd0232239416287af118604b457e402b80560e021a9c6870fc10c5e46185f71b22141c248411991ba046441187a91b86202c4048a4510fe33a421d83bd11ba208c18e887f0aee13342fb83390dbe0c5a19dc2cd0922111c319879d1892185c69f431788ce35aa186c3bd11aa1a82184c82506110a5e01584828233046447182c111b909d618683170611046608c80c500520a5c46e81f7099a17e447280c504ea05c42f085d506c214a43198161010a157214bc119018a157c472416f88921e4c25f4119887605bc08c81f5018a17e401489a511ba208c1de846d129e0fec323854482df238c54a88dc823307d40b780c511ca215400481a10bf200a405f8687023223743938275099a208c1de85e1063a12ec18a82971122225c221838300160cec1498783084e148c236416f887605bc2b585d111ca031401480bf06a60de446e4353851a1e745cb8aa5097d05be1a9816f10fe11cc5c5870d0a8905be34380c500522374411816e86a7238c54a88dc86771e743ba88f70fc10b9647588c30aee13cc5e786db0dba09ec24e87b90c6d0a961878353054a333a0d5c825169d04b6461812c82df23941de838103ea22742fb8577018a05bc2bb883b0baa26ea0b7c0bb003a269430b84af0c6a028400587e0825b11242bb870d0e16185c5404109904a0b92075c1ab06e5031621d816f11c607d43d488dd025a14ec1388267018a208c266887f126e23ac47280eb02de238c062812d11ba07d43d4829f00b623945918109088a230c2b981190a1e0b1460740eb8fae33a4404880b01d615dc46184f30ae61a0c2c740eb867603ac471433b859a13f466d833b163d099e32e86d90c5d0426471829f03ea0be40488b3113ea06fc399410791c60a7c0fa82c506922f5c084810704ce2fcc4ff81bf0476241a0b7c8dd1046194c6be40eb85f2159416b82d9150637aa062c8dd02de238c096805b053e07d407583eb117e22e426588dd02de238c2fb81f5025a2394075829f00b6208c266852d018a0ef429344cb887617dc41184cd10fe185c2748517082e336443f84af0f52129c3ed43eb899a21fc2f28731089613dc28b8b2308e10d0e6058c1d111e27c20b7c2c111b903ae46e82cd095e185c26588eb126e0fac47288dd0582238c4638c7118ba17dc0b7812d03ea2c3c60e84af0aee185c41d8b5516ea302c2de8b4b14ea0edc3ae8a0b129a286447d8a1d053e132c6a28c9b1a3a22745718ae5049e1d7c1c28b83195a1ce463e8c93180619ec2c180eb15de1ea429d834304d6304c0708be11a4e311c57d84ff106a31a40f443eb90fe1ea426688230a521f5c6f88b1f117220241e2844b082e0faa265c8e511ba17dc2bb8617025a10ec2f285ef1186216c39b808514b6105c6a8857e85830b3416089370d890b963b88b5884a7304c1a1414b87a20f3c451412d825a238c4b388dc825b04b446e84cb029615d425c843b11ca0c6c15e82e5075623f41ce81d30d0e079c24d88e5077a12e4172810d03960fec2fc882f108e214412987a1096a37746278d7f0fea15622bac43b03a6126c235414b91ba15d446e88e5025a259c0fa843b063615dc2fc861709d228fc52d8d7b021a1a1c0a5457590fe133428b86170bd9145e41185050a0e2c7a0a5c3bd0bf2191c213852d0f3e01740a544cb887617e417844278f061a0460a43b18c3e109a1c4cb2d0ae904b600585770bf204b41c485290f5221fc45f88b911ba0b341de8b47099a208c40e86470fae33a419c84410956074c0e18a5b088e1a441d84389825a35142d088e3118e317460585770b32326c53086b50eba17e45ba88e518e223740c2843b149a0e7430b8afb1a3a13a41c48c1d0996223c3af892b129a286447d8a1d15ca29d438d8911170632b439c8c7d1926300c33d858301d62bbc5f78c2518261a2c5868aeb0ace145c28a84b514661ea443f8076825b002c21d812d0b621ea443f88dd059a0ef45a384cd1046191c3eb831d0956074c0e18a5b163e1a4452c45b1887623942bb85f911ba0bc430b885b09d20e242b7808514b504b645f812c8b4310ec54a88dc8b3315dc2fc861713b50de6467882307f60de2251caeb0ace128a1cec43b04320e722c3cc710b0d163e3b685f311e5161e303806518f915ee6388a21143a31f44638c5b05e501963d980650f8503be3c580ee8aeb1e8465c84b48abb1e742ee4533983a3354299455b8da220143fd83910d31153630b85dc87d7))) (q (q (ReplayFast.packedGroup 6 0x143e5ce84ed83c623f226fc65500ba1c7411743558b0a0d52269c27711b904be1e6812f00e9132e46f8835159912fe6018c71197a062a21cc621106a1ea444e8cdf19c6104421f8439037223d225ec8df106a2214362418b99e60c5c2bd867b0316188c18e418b993a062a257c4e3095d123646f8835091912be25589a88317062c5708ced092333c44f986231a2111b647080c901060bba235c627004d119e32988231af9046e3c986830235113e1e688c304f6162c648416f906a05ba222c82504811086676836c86bf33cc18b8623063a0d7a1a9cbe9057f33c418b82bf08420d4a221c34302463194119442d84ee2372211c7a9106a188444e89d68843188c68a433f9a3a23940ec8cf10fe20c5c67e82bf0c4634f217dc0c7173a2fe401141f183e2108215fc623060d076667883170c460c1c0ec418b99e60c5c57b89c715c2062c525866f057e0b22173c7bf0f790ab624c8166855324944dc87a485470f3c21e879305450a9630688d8825f198c3d18835025d0a8e6f28952815b238c10180ac84ef237c2718835079e18842a34265945a0bea119c8c707650776601867b063a34140ecc2cd1a2a0cfc337410f821e12ca0cbc7a9032d073644f8c82838b048c694405791c6015c1378232832f220c2b8889d04c9064660e8c0b195a048c072410f838a0762082c19116990396609857b0b0e0db2067cc7917561cbc37a8360819b2c2c586805f01c2039413b4053803a0ff2017c02f11b9012e3ce87930c6500be05e88e1032e00bc27a8c50805f02f447088e5039a00bc16b82d900f6064c0c3402f817a238447280bf039a295431381050ae228f40cb88e3152216240ee8825005e37c426687a900062c6c32a834d0e96024c2ff402f91ca02fc2c4819d034e238c0fc827506920a941a3842d05520a8c1148af5055a0b9c118805319ea02544f58841021e033c066802f00950aa647181f911ca02fc13a8349054a108a0e6c0bd01f223820cbc0bd11c2239405f819718a20b141548a55034e06740e686831aa6110c187820d0dd1073605e88e111ca02fc1548a550c4e065c62882c5020a15c4065883b147a07343c9877107fa2b22221c07f041a35a2154c0bd01f223820d9c3fd036634820cbc0bd11ca041447080bf11c607e40cb80390d061e4c1fe82a914aa189c44e8571072a258c204c83709590aa605e80f911c1065e47180bd11ca041447080bf0d0e102452a8627113a15c441d8a3d0c6a065c3c983fd1a421f8441583cb088602f447088e5017e2954313879109e604142b8889d033a069c47181f9058a0d24152834704ea1ba411482a3084613b44978655158201742d7828309c218fa0cbc0bd11c2239405f8a550c4e04142b88a3d033a069c0fc875300fe27841548187032e10b4221c8231be110b647282c50dd1102605e80f911c10ffe6608d15138e287c5f4871119e20c7468088ec800f184400343f395ca1c5a1bbc41106ed0fae308862511e504164708105121d0f4e4a485aa84f3223c3d9427784ee09e447843b3943e2eac1b643ab95ca093a1bcca2d06bd0d4e166835286e730744478a1886db1c446018361945233041afc2cd1a2a0d4e337833f938e0b2219dcc8f08110c763388a2a862f19c46834307979228aa17fcbc91a0d0b9663f8c9485a71d7450542d18eba24aa166cd45139d0b266a28a00858301741f942a79bde2392075c36d01d50a0659c88e083e7093c18341d583aa238a074c0e911c506ee0dd81f284a7074c3734135826a237a011c0f1004509064a388e4812703f404942238ea2074e38b871a82e3185c21d804c817b02f44724077946601dc25a416191f6287a091cc0b04a5041e3cb88d0817b002405e822307a6151205ec8dd0bee13340b888230012058405e812300120d7c083416183da006a091c8e311ba17dc26681710012048c471829f11ba1334411887f04021f4c32a81d48247006c10487a906be139c10882410a7504663cb86d2818b1f8423e86d4817b002408c80bd018a15ac0b08c570581031644f8122817b046400488e3017a077c30b80c50012238c05e81d318322da41fb40c5801614a40628280817b238c08c856b0012229c29481610f2e02f42ce84af050e11543588c54823315ac0048c570592002430b8797054e00243cb81f5114e15ac1438617095e046418d80a1157211546d187f2854f002c15342c991c630140b082c18b3a0f4c6244281853e080462a829508aa0ad20e9c61703be0c6c2b5800903a6185c2b582cf07660eaa0e9c89f10fe074c51f862b1b461ebc5d6886683a71154225844f175a1fbc6e2412d8f5e18aa08cc761001230640b080bc8207114c30b8a6c82031ddc33240d59292060a062c78f017b114c284407589be0572026c3c5093610b2024cb4b0b7a1f72004c8e5018a046400488dd009201fc15e82d105a61ebc5a3865311c6013415e82cf0f5e21fc26687d70aee1f9c3d2404d8c6607d429d8bf3047e245c4fa40498232239400488dd018a185c21d82bd099a17dc2bb887f0f5e2d1c4118a950c9e191c4718049174207d449b804d08760fec0e9849b18d5013652d8b1f09a60ce43248a9f0f060a4a024c5771186233c1fd8a808013002447182c111b9002608c87af11ca031446e80090016012446e83168093012403f8b470c8e24dc19d40498056) (ReplayFast.packedGroup 6 0x23742fe803310460ef42be88e7008e23740c28019024d011e0b688df008e0c840ef8201069a049c11380bf03420a7415584df130d05b621d88dd0bfa15f41b881df055e12043d4882302da0bc4264884b14f9087647280250066087401288e5040200cc12382cf026d091e30b858111ba17f441183bd113a244c0b6421d843a0b3c09b421d91ba24dc30b8581137e07dc0428447082e23ac3d486170876336c66c881d0d1e2e620b6c89d03ee1ea40ef8617087616042fe8823077a0abc2be848111ce0dc46b6849f093a1d3402e88d31466207412585410c5e1ffc425884f10ee25cc3768be714da155446f8507052e05b41c987950f621772012c8dd004a119c471420399fa188c579413d8f121cec30f8972804b2394470842d004a2aec10180810b2d0096470813d004a326c53a8b77006633b4463821d19fa091c638821d0c4633f45308a4d09f2048c46e846718ba31946058c130d6a2cdc2fd8ae50e2e2b7c5c187ad00ca231c5d58c031982345429489af0e4a018c50f871114521e9c57d82431abe277c5f48cf11a02344468e8ae0848f188c5308a4d09f2048c46e846718ba31946058c130d6a2cdc2fd8ae50e2e2b7c5c187ad00ca2eac6018cc11a2a14a44d7872500c6287c3888a29194633c46808d111a3a2b82121cb3715ca2d2c39188dd07c2246a09ec13d11c2009424180810106144209ec27711b9049e24185650102020c390402591ba208c1de8777004a10b4233898715761a6c32a827f0666239a00cc1df087a1ddc1a688dd10460ef42b282d705b20bec5fc813d1342008c46c805d0b2e132409380190e02123a012c77714c22ddc5268a7509f21ad459b85fb15ca1c5c56f8b831816304c3d68201069a23840198ced11ba208c1de8b4b0e46091c470824311be087415788dd0f52227447080bf0642077c21e877710460ef431581c705ae2fe409e80251ada28cc34186ad0619091e60e842d0246119c4c38661017e019462e825b138631946af89df05ca237441189870caa119c62e87930cc2223c21e8c0b14c21ad459b85290bf62b9438b8adf135e2e0c3928a4d14ea13e460987ad00c60d34463821d049e09ac50f872f19fa108c07086f51982188c57d8a291a2a175c19d8cf11a02344468e8ae0848702bc46e412798be049c23c82a483e3238c46283a4815f1bdc28084250eee0c92019c8e518de00ca056c8dd0d360244470857315761eac0df843f1a620c8c6f44033858a0fa446e8823077a02bc042846711c6080420288a9006617f430b8581126e170448980ad087622a43d481f7088e12e40a684171a16336c4fa8b971a61042e404880b07d61352019c8dd015e119c62e8ae5075e2bec24b8b370e2e2cfc5a58b5316ee16140918c6507d2238405f825f19360b1447184050d6a17ec56f8a4d04921a5c1a18201111e302c29489af0e4a30746568d65010a0d2c2f388c7175607c43c1853b006603846b18d5f13be2fa412187830f52238c1238255121632d417485510215090e68e84be83e31ea4454846711c60804162834b10460ef44a787c90c9e0dd44d4843709ca136c0f889d30e9a137c237824305a9097e46e846711c608041f4834b10460ef43bb825f0d06261c47083dd05ce1f2405f825b058a101445482010696179c12189a909ca136c0f8848f05ab376c09e40af87d2166446e40ad85aa02bc594882d05320ba4056425f91ba17f42248bcb119e230c3bb82c510460ef42c0825f010a119c34182e10176196c23f88e314b62524202832f115216aa1d7c8e507d231bc46e8185058a0d2c37b8abd075d11b63bb86830d3d0ebe3108085086e0ebc2f38447082e23d21f4c27711b90e96471870f07d22fb2192c3f51ae2111c1d286888493298453a87f880cf1e1403340eb863e03aa122cd0911c1080e47081a108d907c604b80f513d5063653081f0821b239415e88dd11c60d640148d97017e176407b820300aa245c6c98275021a0564187823f04d209b41228325155a2ffc0c6422f91c607d41ac8055122e09240ac40b9887a02e20acc159045d07c652684f8815f0b541ac831b057a27540868bd511fa09d4416830f010a29ac25c805503e202bc5be45d98d0e2a922e3c43b0b8d175624d8d2c8b97083416284e709c2376c3d58c388b8f185c671425b91c6195426f890b11ce09fc69942358e1a32aa085c25b0cda245c085418f861e238405f88e306b21c5411a818f04d22ab40c44235861e238405f88e306b21c5432a818f046a062414c8aac8b8302fc08b85ec8b630d040b342e191ba0ef4170410b89ca042a2adc85910a6156a0aac1df11d1053e1b780ed034202940aa814e8b4310f430188f289f32cdc5728717167e237411184f90b0916665ea84f5022e23842c7c6170bd900f601e8ad6812b02545fc458b8e1220ba2c2cca716e616122c4cb730945161659b8813194e2b6c251458391c607d41ac8773006612ca2bac5810d3915ce470809117f22aea0c7c60d031e239c11484de84bf239412f8bd489db223c5f7426f91ca0c8405f84ec80b3238c2ae805904de07d40acc65502b11576471835900b209bc0fa822e8a771df43c185a4849f238c0fc805904de08ba02fcb37049e2cfc27c82231026329c02f899c815f11e4057452d9236272a294c5fb05a1148e14c8b008a2f0ef41598d670311)) (q (ReplayFast.packedGroup 6 0x20408e40538032014c172405d91ba1f5c41189aa80a72394023885b11c200642b7805300ba1a1c03082c511ba19dc596868511be1304549891905c606aa030c85b0ade216442e884b11ba096c3028b471046133408b82590d22193c19c8b1f153e0e1c21f816b0b25017600c805d05c2238447280530032011c02e885d10b623744b388e3040212c4030867711be02fc3cb8085058a15bc33382a50349018620e84f511be18841b4405d8032014c20e804710b2217442588dd04b618145a38823099a045c32783390426063a029c019008e216c2b788e510b2238446e896711c607e4029868700ba0b141a384b106c62cb413b85cb017e246462180ab0a4501760298687003223744b388e3118e31c46058c5d0b7a298435a8ae50e2e1d7c1c28b4b14ea29340e98b5312ea2ddc5f08c1300ce2afc169894d0e4a1eb403183bd0c0a3474472804710b223846768b4704d6096c348864f11be045c24783f91936042c60181bc80a7237403080950936000c00c896711c607e41de860511c20b543c18053087e017413b42d5842e011c472885311c2006454f848f021602141fe84370912121c27085a8812b011c00c88dd077a239442e88e104ee02fc152818280c3006446e896711c6231c6388c0b18ba16f453086b515ca1c5c3af8385169629d452681d316a625d45bb8be11826019c55f82d3129a1c943d6806304960ef43028d1d11ca011c42c885d109623846768b4704d6208c26686f50c9e2bec2928339065a159c3f48d631936042c6228d5f1806328c4ee8cf113de204418b830719e227cc24882d480a70184029405d841a0d240b3847500ba06fc04a8b86855b1004156429d948e12d432783e684cb36046b141c78956059a023c01904d6071c023801911be002447280850aee21fc2a28709175d0866092854482bb04941e6853f1202335c0ae41658cce17e41ce8797018a041c3f088370d0e0a7425684b4808f006413580468273238c3be8138809b0f3c2b8889f0e261e5c092841506aa2cb421b804d1149011e4708019008e0594472828510aa032a0b2c04711c20064472816510aa006446f88e111ca011c5ad8abb087e0594041808110fe1ea408e419791ba086410a8b6310462522062c6d90f421d342c6409f8cce1e5c0d080c5189e027c3d5411d84021c84306834d023a237451a83bd103a13346d78de882cb238c4b388dc808f006417281c711be23844728047083a1e5c00c8713113e02fc2b8812502ca199c15287a1032e2cb41ba856d09c220342c885950b261d34132816685cb15c444e845b107506963d083fd0da6313c25a83cb192e111c0d282fc84cb10fc0b5419787fa1b4c51983cb1b390596470841d0f2e02fc18d8c7b185a063c109821b082a2aac0b58165087e0f446f1418f8f2e1e8433282fd12aa193c55b874d078a124c02cc43f08b1011e605801916ee237c53086b515f60fcc47088e514ea29343e58be11826071c60e875f070a2e0c656812300ca02fc68e888f05a2253450c8d650ae22d2c638857b0b0e08341728cfd008e0b1413a8347054a016434386831aa623f464d88dd15ca0c7c60183bd12ce19ec4718c5d19460d244638d0504ca27bc4ee8d5f1ac6128c29d818e80b3071c00c88e105ca2d2c4478c1d16ee302c53086b515f60fcc3af82d1129a28641c28b83195a359453a8a4d0f962f840918c1300ca161c0238d1d11ba2b94638812312ce31746328c7911c6231c1de86051816304c60e8cad0b0e15c443f84cd104601640cb8d631abe277419d84bf19361ddc1ee848e832f18142b384a304360ce2023ccfd18e2347467680cb032e188c4638c5d18ca0a5c63c83ff19361ddc21e88dd0c0a011a172c8e5059e006409b80ca85c30d4446e896711c50b5668b8ae0854b12642008a3d0c4e05ac6a781888197238c20380ca853b085c022843b153e183c30e87810d261dec34883b0852f31c446389a682170064135810a838f0a5c0e38019087a2a5446e4297838e00644728297152a237214bc43f09050a2e21f843b1575071e00c826b00322d2447288e311be02fc2be82af17aa071a085c2af11be077c0858a9084d71fb446e41c7838e0c840ef8b49017e2a4c65b87af05ae042c5fc843d1b6a264c5468a8b10fd097e21d800b12c9096e29e88dc84ab277c145424f918e2eaa125c8c7143d07162e285c8837b07143118cfd1982345450f8be90e220c740de4247901e33720d1c5c70c2e10ec27183cd085620d42ac89a90cc632044eb815d17ca1b7c35c83ad0345032e47180cb01d1076e30a84e3106a076a113c54b099213fc298421d893216c20decae119e2080a0b6c78f1539049e46e85fd0eee208c1de8d791ae1042e16b82d917f2055206ac8dd1046253c45d864716f900ce3cb866711ba17f441183bd0b8e023c284810b0a7226a435f80d4804b237441183bd06e235b44a78a330c9e06f44d4402380d216246a1401991ba006423388e28033237401285fd0066239410e88650876006402388dd126e0214216843b0bfa049c2b282d905ae08041a68823077a2fe405f80230b2e27d401b88d5134211bc4a7864f09be294c3a64127887617f40fb861705e2111c42d8417105e11a466c40478f52237441183bd06e211bc6b6894f1466193c3a684c9129219d453e401991ca009410e88650402) (ReplayFast.packedGroup 6 0x10fc3068a9f055a239427a8c1d195a359468e88dd15ca0ef4266882308ce253c25d88e318ba193c46383431b0212d450e8abf0d160f240918383194633f40ee404796ee302c53086b511be0fcc3af82d1129a23845268a750f9624445c18725007e2d2c5f08c130f5a018c2bd84f50246161c64d8c030cf6238401f88df09ea34740058afb18e22ddc06588dd15ca0ef44118467129e238c62e8ca30c9e231c1af8d8113de358c242403f8016010401f402d91ca237c64c88e1009200b2020c87f083500fe01f85b900820a1444d87a9008e1e9c4728381087e01d2023c0410f520a14029803f0e26011c43f88e111be06840538c99031210fc30682ad012a237c47080471579025609280c5013e1a1c3428b2d1b7a2e5c262898b0d222a7a020c26b00a6011c47088df0342029c64c802d031100fe1358d1d11ca014c02388e111be029c55e8c9916b60a2c01687a9012900b604188df157a06844728af906360e0c4ea802d0362052401f831106260102029c26b0f52002c085889f0182223c5bb8c0b0b7a298435a8b4b05a6253446f83f30ebe0e145c18725183a32b46b288e1014e15c40238c9b10fe33b40e6886718ba34741a18a75149a1e5c3e58be102463194097843f00a6175440d828511ca06a41d98cfd01422a92085cc710182223c5bb8c0b0b7a298435a8b4b05a6253446f83f30ebe0e145c18725183a32b46b288e1014e002c2b88047193633b44728d1d14ea29343e5811d17c2176418d8c13024615ec18485870e22300c31182a5060e0b3433782c9138e3454142839b0a860bfa060c8e111be011c55e40a78182096a024c8e117422aea023c2850092029c3d38049014e011c47287af10fe238446f8b5b15760a2c3068ba1055a031444d866711ba00945a384cd10461a445ae82730231029e02480471a3a23943d788e1014e10fc5d0826b0129029e02388e5157609ac46f4095911e30745268a751936002c43f8b771816298435a88df15f62d6c1d5860d0ebe1f2c15682d1122225345c18a19195a359408581fb11ba2b9440e8d8104a501d61ec874d0afa2a7c25a8413151a029c30086090f3204f2026cced18ce093c63c8c03057e2fa43a18254809323940ef80470f5e21fc2be8075087e012413588de80932a7c47288e116b602fc190860d0951011e68e88e50f5e326c6768b7711c2002c6058a610d6a2d2c2de857105a6253402385b9039a317404a8c1d111e286447d804d174229d467e8a4d0756188c3af87cb070a01245f08442808f09ac5268b7718162d2c53086b50b7a0b4c4a6800b012a223c60e8a1918e234743d78c9b19da2bec1f98a750ebe1f2c1c2804917c232b460981231aca161c2bd86f51806011c3be8ca303b1011e64d8c0b16ee298435a83f3149a29d43e58be1182630743af8385009232b409185871806223c5a585bd05a6253450c8d650af633b437a8c71001634740658a75149a2d2c53088dd15ca259c4118a451b022b746b088e318ba328c6af88c7008d0136005857110fe227c433812f0c420132097c57111ca238446f80bf08b205ac1e5859309c2240208eca7518162d2c53086b50b7a0b4c4a6888f183a28641d5875f0f960e140248be1195a3594085cced19fa188c0c840cb880220a446e40958ae223943d7887f0afa01d421f88e503be2a7c04a826b11bd025647288e1017e0c8465b82a5151501d615781df07020a341088a9a80a7100424c841518b2059a023ccbd06bd006620084990869002e03a801900a604c404a80750032014c2fc804711be0024065810b0cce0474005885910a610ec1c688dd077a131c2978525022e37b464b855a823b006403a809500a6237408e8367080a238c21d8a94823b00242b586170745042e4728bd503be0c8408b88dd0616131c5a740cb812a0b14472409580320a1403ac01900a6011c4728075012a042c201811d00ea011c472801900a617e404a810b06a2032a08ec12f11be002c2ce410b8876014a065c8e30272101c3be82b88157138c41a8548812b002445f885910a631bc46f856b0c2a0254106834b0af102560ed843b1366138c41a83b9078e16ec2da89a905ba27441f88a23038501d600c80530bf2011c06588bf10b2214c45c81250876025403a801911ca032c05585b904021fc203ac0750cce0fec0e38972812b011c02980cb1096216404a843b11be006402985f9094204dc1ce8797081e31ec14e849b078a133a04ac053008e214c42c80190196239421d809502ca02542dc820103be10ec45c8859117e212c2fc84a10642042c315833504be0e7408e860f096a1dec30f815f0caa33220b2c8df07b20e7430d8ce0826f199c2fc87a70f2e031446f84a10016046446881650d0e1ebc5cb411d873a375a085c4a1064212b2065c0530032002413588de8157006402980cb021602ac10f88df00161672055c0ab11ca0b3c09b410b8196014c00c856b008e002446f86150216138c41a88bf10b2214c45c8a89095e200c2dd85b50609042e05588e5059e04da065c43b00a502ae00c80ca80c3229c0ef856b0bf2185c69c88df0942002c19082b5095a32d4030409587ee045c12d40619ada258a029c01900a601844728c6f0509018603088e518de014a033cb970c621482030c04711ca014c00c826b11be2aec21f885916b6032c42588e10106)))) (q (q (ReplayFast.packedGroup 6 0x350c5b984a315ca01a2012c8df002e00cc0048b37005a119c63885fd004a00b446f8017006600240a78043166e119c47188c718ba302c53086b515f60fcc3af82d114ea29343e58911135e30744478a1911f631c450e81f519362b94111897506862afc601867b021a33b419f8ca3024601a42e384a2804b347400587a90c4633f402188e3118e31746058a610d6a237c1f9875f05a229d452687cb122226bc60e888f143223ec50e81f5002e10ec64d8ae5044625d41a18abf06da33b40148091102e27d44d2889d004900ce23388e303ea005c49b843b10460ef40db8797024a251401f80170066237c05f81a10f2e10ec0a585088067226c3d48017087617f401287810ef600ca01fcda1011e35ac2e381830c9e0e9a016c0171b0a00ac471401791ca237401680a50eee208c1de801709a61a0c15181010a562a9c29a8336802f01945bb8a610d6a00fc59b85fb15ca1c5c56f8b8314ea06346058c130f5a14a44a6872500c615ec5268c7111ba002c46f8afb002e33f431180ad007e005c47088df017e2bec0328b7714c229d40c68c0b18262934016800b0182237c19088e1017e00b421e88dd0eee2aec5ad869b032a0dc46b688df03420adc3bb88dd04fe0a24341805517da2a641558db08183090c622803a815b048c233858711c631744638c65052e31e433d80ad11ba0ef4411802d0d060c543f4877712761ea447080bf087a068434d8517004a12744488897072e22dc22840ad8486357c68e89dd0676020201dcc0b14ea2b940c68c130d6a2cdc2fd871715be2e0c3d685870c4633f4294894d0e4a018c2bd88dd1a3a2f5467686f506c207c414b846715a5005e57d806516ee298435a803f166e17ec572871715be2e0c53a818d1816304c3d68529129a1c94031857b149a31c401688dd1046238400580ad1696090c62285870182231c00b806511ba00b446f88e1017e0abc0ef843d0eee208c1de868308ce261c3c987e907ba238c32a86e10d6e07d41818ba700761d34275883f1846242c20f827f02d62f8a00bcc1d1abe223c3418467130e1984633833d0fd2317432a8c790cf61b844ee833b1a3a062c0ec83bf19da005c08f855d021d030641183bd11c6194c23640ad91be0c6c47080bf005a10f43bb88dd10460ef40d0869b1676145c1b88d6d0d06040423f84c9135625245ec40a59046191c4bf40a1933221a204fc1ff0391019646e800b005a0ef43bb86831276208c18a87e9024a1e343818a2f116e22f42d0843110e21ea412882a880ab237441188e309ea2d42026c04d111e272a016cd1d007e2ddc5728a6114ea063435a8b370bf61c5c56f8b831816304c3d68529129a1c9403188dd08ce238c62e82f30496015433b8afb11be23844728a4d0016227c64d8823077a07d43d48667005a1ea446e846711c607d447288e100aa19dc46f80bf0f2e227c41183bd03be0abc2be83811a6a253c23b864f048e24743a686270a2d00b60918c65049e300c33d802d06b201d467e805304aa357c1218573058e02b2016cc1d1a3a238446f80bf15f6326c57288dd007e2ddc0058a6119da01940ec8cfd04aa357c121802d16b501d615e8d970bb208ba032cc2518161ad459b8529129a17ec38b8adf17061c9403184ed00ca33b4311807519da1ea43118c0b14c2316c62e82330de221f4329872b0ca205fc6338b551b0214b203acc65076608cc5f5405598e2326c5bb8c0b0d6a00fc59b8529129a17ec572871715be2e0c39288dd104623840058a75031a304c3d680630af6027c269812308ce161c65188e303ea239405f8245014233b41ac8d1d00a633f415e82c3039601d46c985d904ea2fe402a830f030205640d382288143326c605803f16ee29d4572818d18261ad459b85fb0e2e2b7c5c187ad013e048c2c38c0311ba119c6388ca30a52253439280630af619ec0058d1d03b1027e5bb86b5007e2cdc2fd8ae50e2e2b7c5c18a75031a302c60987ad0a52253439280630af631c464d88dd11c2002c157846711c6317446382f3157e23940aa862304ee02fc68e847719fa13d42104095913a275c04a882514fd02563bb86830cb6338c1238b048107300c33d80819a0a0de2033c2af190d014e31181dc807f002c020803f0f51011e1fa8b2d0ae22a242dd85b5107628f43d0889d127e0f3c1ca81b30772126c1f2879b090e155c1ed403f84d6011c01f88e111be029c02981a10312183447284f5193210fc04180810e260ab44ec88dd077a208c03a889b032e1e8404f86870d0a019c596407591ca11c4552805985d60f52029c04711be2384053800b10fe15c444f88670e6a1cb446e8605099a208c17282a504ce12d413980590ba9011e447804704d623942be8c1d1a3a1e0c470877d11c6293453a88c718ba31c401f862319362ddc0058c0b14c21ad446f8afb014e0eac3af87cb05a224444a68b8314320d0c47d824b157e012455d8ae500a6020c472808113b211c405281cb05d628ea029ccfd03ba328c091868b002e047c2c1404998e2238c4638c5d16ee1ad453a83ab0ebe1f2c4888b8306862afc64d8c030cf634745a58be10246328c1af89ef13ba2b946af8705002e047c2c1404784d6223c638803f0c46326c5bb88e10016302c53086b511be2bec05383f30ebe29d41688a4d0f9625344888b830e4a011c0d08c990312) (q (ReplayFast.packedGroup 6 0xd0c50e8abf0e22300c0ec8ca3024609246a140598ca621f4664404d809a002c47080f7124603d407d84d300c6223c53086b5166e14a46058b77129a238400580f9009a016460e8a1909a603dc07a8c9b005231c42fd88e51a3a365c4fa80bf063633b45528a75048232dc5d08c11149a0a4417784b707561e0c0d781a715be195c5c1894f195a194c3238d6511c6317446388e905320d0c50f8abf13621c44601841703b2111c65186f702462b9c02f4063825217443d4889d0cba198c12388e500c61aec35c862111661bdc46e406391c227d405f84390cb6278465a4059855e002c47080f501ee078402680fb00c6002c47080f501ee078406d82af009a248c472831900b2019c4778381051a032428788e30422339c65b88c10ca621f437780e90f5e253c16d845d08ca1af45d24063825217443618d3508450166472817908ed00ce472831901b62af405f8ba1196e0e0432b8032809b34746058b7714c21ad459b85fb15f60fcc56f8b83009a30746568029001623840768b4b167e2d4c5268a750ff21d9c60981230b0e223c294894d0e4a359464d8c7111ba090c2338d5f11c6317465188c7097d0156638847a809b298435a8b370a52302c5bb894d0bf6237c57d83f315be2e0c392800b11c203b45a58b3f16a603e464d8029009a33f43118d1d09ea33b453a8a4d0ff21d9c60987ad00c603941218c44809b0abc00588e101ea03dc0f088df064e239455e87571742209406d865711d200ce036894e8053002c07d803301e60bdc472800b006603cc02a88a7005203ec21d8617083a0a1c2ce899f001600cc07988a70052237402686bf085d015646f831b00660b3c0058a6b01fe00a415389191586000446e88250bfa0e8426184410c2e022a026c8230bfa0ef400580fb0876185c0b8821d050e2ada019c02911ba119c471800b01f6199c44d87a9024a23741de85fd104607d401985050c622e32022c89f0cee10ec30b8bc11b42167402284e507a211f40698977085d010e0508862807f239404f865515322372014c8e10052002c07680fb05ed00a600588e101f203b407b80f501f6237c014804311be002c07d88e101f203b407b802901ea23940f1803e80871ddc341865b0f1a227c38188e5017e10f405c89f5116e22f4021843d0d06239405f831b154a2e8465b8c4b159e05b408040438f52199c4338095048e098c43886110e7e1d1444a403f91c21e34341889f0e06239419080bf087a28bc45b88bd157a32dc3d7886710e200fc4728321017e32dc21e87770d06196c23b8c4b0cae2b3c0b68ab6807f025412386670c4e1844080826306fe23dc3a386c907260fbc11c40298016238407c889f01f6010c6058b7714c21ad459b85fb11be0fcc56f8b83007e30746568529129a1c944478d650016238407c8c9b01da2d2c59f8b53113e03dc07a80fb11ca347405f89f514ea29343fc8767024609e41258055049623943cb800b11c203b420e80f501ee27d405f8d1d01f2049460e8c9b113e2ddc07d8c0b1b2e09045528ced104a1ebc5d08c110e22312c47484b7006e0d742d381631386195c026824d180a199c270802880ab33f43118c050cce3174632824f0466020c676825511fa357c41b89c3085e041c1e28bcc8087238c378887d0f52219a014c437005100fe46f800b11c203e444f80fb157a1ebc01f88e30de221f4433403f94c21ad459b852918162ddc4a685fb11be2bec1f98adf17061c9400588e101da2d2c59f8b53149a29d43fc876718261eb403180f701ea03e41378ced1a3a326c07d803f11be239447080bf08ee0e0201fccfd0c46301462e82f3046631941218c44805b33f4311802c8017002c47240239186160404d8683023602342688101088a05ba00bca1d019d002e00b802300161ea444e85810f4a11cc4618afd0e1a237409383bd0bfa208c3e78b7c8047008c46e402d9a3a326c5ea8420804b188c68e80828047005c01184ff0bfa089c41183bd0dee171c1e783cd0c362eec0f48ab7131a193c34385dd129e1e7451240238046002c00b843b0bfa185c2748d1d0b8e293457d8a75005a31c453086b511be0fcc3af82d118162dd44a68009166e2b7c5c1872508ce317447d88e3118e287441183bd19362b940c682f3157e300c33d8025002e10ec2fe85810c2e24dc41183bd0afa253c06a864f082e267c44e84db127216ca012c12319460d7c31187a913de02044ee8cfd1abe246c5868aeb0ace360428a898d004a18e2019c441077a24dc014402d8046208c00b85fd077a002c21d8467024a24dc3cb88e3128a07d444f8617083a1674274850514b6162c23086ab0f5200a64718797088e240420c83a90582219c39e888104e2137c1188783129d006e00d87070411009615e831b09ee296c56189d50972016200dc1ed0376006a011ca610d6a237c57d83f30ebe0b4464d80170016302c53a8a4d0f9624444d7802d183a223c2338a1911c6317447d88c7006631c40048a1d166e00945a585c716a6092468e869706862afc014802d08ce238c463803318e2317453086b511be0fcc3af8a75149a1f2c488802516962d4c00b8009166e092434b8343157e302c16889af183a223c50c88fb143a326c601867b0b8e34742338a4d15f6237c00b800b14c22b940868ced03b2328c0118122805333f40298ca30246) (ReplayFast.packedGroup 6 0xb24311801a8067330400d402d84fa07ec3f58766805724cc4ac863a804b045c05f80248053083c07b804e804b23844618574803734546bb40199a3a0b3200bc10311c1002e03583728013006c00580f30012006400b82090e12086200dc0190012006c0ae80168037237400b80190bf2237c25080090016006c07d81730089006e21d81250806296c2c74009802e0064004826b11bd006600588e101f2006400b896711b9006647288e1001603b457288dd11c6231c68e801b18ba2ddc53086b514ea2934012867711be0eac3af81d117060d0c00b8afb0f962f840918c65049e223c60e8c0b169616f4169894d143223ec125841d113e238400580fb10fe00a464d802b0032208c03a401999fa1ea4029886704aa1cb46af826700320992015cc03002e133443f8605003629d45308a4d0cee0eac57d87cb17c2048c6328b4b001603ec67686f506a6277c3d482e5103a357c19c85671ac500a646e8823002e18141de800b01f61ddc341843d0b6e0f4c05d402591ba238400580ed005220d4012402991c6231c638801b18ba2ddc53086b515ca1c5c3af81d117060d0c55f888f183a302c5a580170b7a0b4c4a68a1911f6287457d8a7503e62f840918c65052e19ec5268d1d077a208c014802b002e21fc1de800b01f61ddc2798683057610f41738bcf0f4a12744dc402b9936012465187830ede0d7c4a7840100aa193c6c08d631abd00a600b88e3118e31c400d8c5d16ee298435a87170ebe07445c18343157e223c60e8c0b169616f4169894d143223ec50e8a7503e62f840918c65052e19ec67680290082005a014cc9b19460762012c0170bd2188400d8047002d006e00d801712ce237200dc8e5004a238400d88e30402005c13588df0012096c08b800b08760fdc0798060804b006c07c800a804731c44638abe8037006c02080168037006c00b826b11bd006e011801700122374411801a804731745bb8c0b0016005c0898b5f14c21ad447080ed16960b4c4a68a75149a0eac3af81d117061c9447d8321014e077c65b887f11c603ec46e8ae504d60ef4266860503a62bec5f08c1305e6092c27a8abd0f5e291401188e103be00ca011c02d00ba093c19c8c650ace0d6a00bc017004a002c07d8023002e1d04012402391c203e437c8b90802f009400b88c30eee08d401e401791ca31740118b770d6a2cdc2fd84d307e62b7c5c18343001623840768b4b167e2d4c05f888f183a14a4605894d143223ec07b80f501f200a447188c7004a1a0c3bb8c7101f600ac21e87930ece27d40918c65002e00a447188c718e231740118b770d6a2cdc2fd84d307e62b7c5c18343157e223c60e85291816253450c88fb143a002c47080ed16962cfc5a987670246319414b867b18f203dc07a89f5017e03e4012831b196e19844e18d5f13ba0cec01d401799fa188c3d4889d012a1e94308862510ee21c447b817519da347400b403b9a3a365c01f402391ca00ec012804d0016113c07a80f703c6008a026c00b11c203b401d8025015e237201dc03b1b0a237201fcced03b100ee47280250eee00ec4618235007b23741de85fd126e035201dc8e318162ddc59b88df07e62cfc00588e101da2d2c5a9832103be02fc65b80250eee1a0c37d8ca7182600ac4e189c901f200a415788dd00760aec0e7803f0dc200f40f7402b949a0922012c02508ce2372012c04d087600a447181f500b2002c3d4889d004a04a421181a30cd21e740a2805e804b00a447188c718e23174447802b183a302c53086b5166e14a42fd8a4d14ea0eac56f89af143223ec50e8b3f00b2188c67e8c9b00162bec01280f301f210a45a58b7506862d4c1248d1d157e1d9c60181230cf6328c5148d051a2a2b841018cf30486018a012c02911c6231c6388c5d111e00ac60e8c0b14c21ad459b85290bf6293453a83ab15be26bc50c88fb143a016467e8c9b004a013447181f511ca002c076817d01ea03dc4fa8291134a019446e402596ea2e0c1a18abf004a328c27c81228057013402c843b00d2013447281df055e238c0fa800b005603cc2be829500ca2372015c02911c6231c6388c5d14c21ad459b85291816013402c88e500562dd44a685fb07e62b7c5c1872511f6287459f8afb149a29d467e8c9b0016019c5a5824916a61d9c60982f3157e00946518243188901a609486c30845019e46f832101e205140a18aa9150a07ac29b814080b3016447240639abe015202cc04d085a002c30b806700b2018c02686170b8e01a40c288dc80d329d457d806908ce2372034cd1d009a23ac3d48059193600a447188c718e2302c60e8b7514c21ad459b85fb07e62b7c5c18cad111e317439c8abf0a52253450c8d65143a300c33d8a4d11ba2b9427c83bd104617b40918ca306be01546af86eb16162c342b185671b0214542b48a330c9e099c3ef83ed129d019e53583f90b822372031c00b005201340ef857d039e0abc07d85d1052a018c46e80658c2e002c07d83bd104607dc21382b3122a24dc4a78447065e193c09f874c80c70dbc02fc14304b901664728029001601340be80f501ee27d40768b4b01f205ec64d8c710d6a2cdc29485fb01f6302c3d485d1051a1e74157842d14ea293421d8617075613542ea8b3f15be2d4c4d786e51a3a2a946cb8c1119da00dc0b1805912ea238c62e88c711f6))) (q (q (ReplayFast.packedGroup 6 0x1932039cc5d11c6231c0b0403385da102a018c151033d006651480330062007400c4017802e2382038c02f146100ae01588de80cb0814032405f8416017a035c02f17e1019632a87191215018e3108ab3189500c6018866e80b323845ce8c16808f237c02a8b37073100be017800880630b2400e4029882200a42d6401d91ca007414d88e2803b002400e803113d90076018801c808b185c2c0889d11d619fc3f04031800a011a00ec04700b60d3458c8201053e08c41388035008a01e439080590caa01ac01880630c2e160444e8065040200d402280790e42011c58c80590caa016c1a6829f04620074035803100c6185c2c0889d03ca29ac4fa853708be0d142738093107e2374042800314da24dc425885b137e111c2bf814d0682342c04084b480cb1b8c3ce823d068a01943d4826700e20e7c123831b1586332442586c080e3185c48e4045840200d402d834d16320a7c1188c55052629ac11e823f068a0114390406b8876018a032c1f9006a016c14f82c5069a03fc07e8a6b036a17c44ff81bf047608da031c01d11c1013e411804e80a3237c26b838e808f237400e88df00a2237c47084ff006218542c0804711c607e400486f7006a132c1e782cf06ca2f7422f80ff01fa00042df89370bb9014647085810c2a10ec4618a6c808f011c00e88e0809f0eec4a7404791be00c430a858110fa24fc54487a908760d3c00e828111be138c27f8615106a04d40bb851b0cd6147441340318062119c46e404580f2081a01ac00f002200d2018c00911c6080401882f90aca165c16b82d9006b079c3994031803a00c446e818511bd00c6002800880530dec66c4025956a2ada00fc8df079e188419b854709ba1a3200bc9e514aa031c03d400591ba001400e80b50b02005a002c025113a007c4708c1701f600143b28b9101ea03dc4fa80fb00fe238c14f87a9009e002446188b7117a26543b5807110e22664424822b00fe195434188e5032633dc44e8793017e312c5b2884d01ea00a418d89f511fa32dc62686dd006a0ddc2d787a107160e443ec4029817e312c32a8683113a091c32580750f42337c626883713ea32da002c01f11c2009460b89fb113a237404182110e1a001402387a901061be447187630eb203d407b89f501f601fc46e804f0456195441183bd0d3d007e44e88dd0b02230c021870b0e1a166a002c793004a0a8421e88dd000a230c45b88bd0eb61da44708b6f09ea01fc07d80f501ee312c08282ef13ea365c59388fd106e2b5406884f1003e12dc01889bf0782314c49d8376803f23845b780f71b2e03d44fa807f004a064c62580fb113a23746ab89d9000201846de8075011e136c4df8bb1076a00d44c140058f26009402a82a1113a10f446e85e5032601fc6258095003e003442680f700a202cc0148a7913221604095841f07a20f3c1e2819d10ea16b456c84e514a207140b48005008a12e446e8687077a1ddc198859a808b2c9c5568ad5008a035a00fc055087a007c0f389f5012e3104032401f812a01fc02a8193054210f45938c4111c6055c14f805b06b2144c0e08ae30462018c158826d006e12cc04c806b00e6048400f815b16021d5a04ac43d00c21a0c568408f82122462023c29f008d00fe4708193007d023644084a50162299203ec3cf0f261b3c36583d705bd00de03e803680cb064c471806100c9022e23388dc810703e407d889d008502063d48cba80e31e4c2ea404d822e13fc0d64027804e0132037c07100de11ac58e40758f2622241a0828280e3115c2298b64803b2394004807f00e2085410b83c5041a01d42e9801d0d0e196a03ac083010202fc03a88de810301c41e28217042a002404187b5017e020446f4083801201fc5078c4b02290206231843b141e045c4a8407180e2238c23388dc80e30024017807f00e2237c05f8c4b016a10ec60d808319c6022c32a82ed11ba020441184b50f5235ca045c68700120a7c10081d517da2372041c009005e306c23c820100fe01c446f80bf189602d421d8c55164a1e7447c88dd1046020c3d782c51466224c3ec865500b1020e004807f04022c943ce805b053e0d3407c819317ba1a0c5138ad1047a08c2038c8dd001201fc03a80708103086c112868707bd01d6313861b110d01c6038846711c501c6004802f01f2064c03f820118360a7c33c84790e3e0f3c49680710012157c41a83cf00fe080414f871f0cba2342038c41114662bfc25a84d909f501be22b845313c901b643e8b95180d01ae038806f0241015602a800880d31ea46df406783ea2c3a032cad70899018e56b8bb50865008668188e0803f008400f80dd016d018647181bf02ad017e0f28a02806f079c0618036802f2384461801680bb0c04148405991c60a7c0ea404581ce011202ac02f017a2382029c6870d060a42017c02f04ee2372027c8670f4a084455c404d8f26237c1e78d2f16f2197458e87e1091a0b7a020c7930e5100be017804111c60a3c46e404791c61be4462840d07c5010602089fb11c90106020829f00fe191414886330d0e278402340498f4232ba020c02f0081011e03f889d0ae2239405f80bd182e312c42680f5072a258c4fa8408808b037c259403f973a06e200dc8c718e20cac0118c030cf6333400d403d972a2e4201dc6ff0dfa1b1a00dcc7917d2341451680190cde) (ReplayFast.packedGroup 6 0x9dc27f896d01d62bec32a8065188e015c03d802d0036304402f8010803324041e5803c800f001c46e4003801200344708017001e238c0fa802f166e29d41db85fb002a016c3d4829f18ba2dd411682310b4a044407088dd09fe141c4bc8afb0f0e002c56f8b83000600645198ae5188e00b42998073003e177c45c8006803f002447181f5053e23842c0889d0102024c2f2801b08aa312412b87e30e3e075a00cc277005e238427f88e503ea1ea40008005001202740a980eb04d209b417c811700b60a7c01a8019001219540cd837d0242209401940199412007c0cc8ad500320364058813b00d9007e32a8121104600ca001c009001a238400a88e5001e238c0fa805b053e08b411888dd04ee09c432a88eb0f5220fc0018a3312da007c0cd837d104a35cc584401f800a002401b8023005e238427f80eb11c609a4136811700b60a7c5048ad5045202a427783d10a06177c00f8019010e023200fc71f193e2e9a003c00514660f1400688e111d6129c07784950ac2168c0034019958607940084017801a23840fb88dc802b00342f688dc8023001400482f9146a208c23c840b00221f6a007c00d11c200ec006800f0dfa1bfc00288e111ca160400a81f711b9005622088dd14b61a6c2f7400f801a23842c0889d01090036002800901da227447289fb11be003408b8c17146e16042f0850b0a1a04cc0078581113a2e54042400f91c6016c034806a801b001400488e513f61932000c009000a00c44708193001e01d446f83cf11ca03b40008017001a238c03f803f0c4e289c08b84b911ba140425e4001801200c4470807f000a002401888e111ba00040c9807511be0f3c07689e5009a189c41a848d00de01041e1865d0012001401888e1032601d446f83cf0d060122006c683001a2392007c00f11c61a0c21e879315a1003e00788e480231954115400f8d060036002800900622384076819313f601fc2af89e511ba189c013400591ca23740048019001e0f3c46f80bf002a001403f800d003a011c471400d8032003c1e788df017e00540088009003201fc031800f079e237c05f8015113a00e4021800d0042178c01485cf0bc2256c14f83bd00a60092008c04711c5003e0048019000a0044006807f00c600e444e800f11be02fc00a801f053e00740258053004222c402188b90089007e6c288e2801f0024002801f001a006403f8051022e13fc00a8021003a0794471887d001d014627180090032004403f8063113a0fd441a8277015602fc2a5854f002a146441e8388800b0024002827711b9007e0048011003201fc031889d106e015402c843d000a237446f801f079e014202cc05911c6015444e803901090166004889d00aa006403f806300b220dc008800d00720a7c00e804b00ba014c0108a0d0086051c2f082f480b3002400c8055106e003403f80630072227427188df017e136c02c829f003a07d4025875300a6008444c88b100520f2c2f1844b011d016602a889d007202144714055801203ec2c0801516de045c32640118032004405f81170c99004600480190abe238c0088015801203ec2c08c16802300e444e8084801f00e444e812d01050036007800d0022005401c889d01090146028807c801f002400881e7001e238c5f9800504ee2372023c039113a021200ac00901f6160402c40138012004c00a80f500b100e601c808b11c500e6472808b11ba09dc0048047003201fc108882303260ef401c8035003a2b5c031829f0526016c3ce8687113a061c2c0805500e2173c2f185e100520092038c581113a1ea46df40558012160400c807f00c61a1c44e822d00e2195401982fd0b8e0e7c3d04025926e1604411889d1226149c55b802509860f14323854c808f0024002827711b9006600c88dc8077160444e808504c200ea01ec7350a1100760048011002a07945b8401b983a335467e88e10062326c62e8c0b111e006a00cc8e10c2e160444e85ed0a0a141c00e80190d0e027a00cc00911c2185c2f685070a0a160401880a111ca10ec5ba8b4b0146237c02a8b3714ea02645c1809b1b4600f462e80190012238401888e503ea026c01a807913b20024470843b0c2e17b408b846700b60a7c0fa8b3119c62c8c32a8d53156a025a00cc089008e1e1c005895d183a07d44638c9b113a1b8c3ce85d5028e029420e859f18e22d846c38ca70031029600488e10062028447286170bda141c21d85810136368c3d789bf03ea1b8c3248b990f3a1754671848b0d7e025a00ec8e306520072050c8e111ca185c2f6843b0b02141405188df013e045c21d86170b0222743438b2d0c56176c20b831b085e2b6466d409f91c2185c21d8ce30bda141c2828097042a085c55a8cdb0c8e2ba204dc00911c2185c21d8ce303ea0a7c2818c430e3e175404b4099876e17ec3c38ade812f208c47086170b0222741de85fd1226060a044c00911c200c4033406d976e10ca018c8c30062237c46e8501044209ea018c009000a239200dcaed0035008e004819901c60224018401983fa008c00c401d803a01b200dc01d003500f600e803c808700740214095803a13f2049c01d0595023e00e8b80810b007448f4083803a219a040c01d10c501ee2a980cd11bd01d647080ed16b6239200ccced18061bd467e8ced0c460062017c05511be00bc47088dd09fe)) (q (ReplayFast.packedGroup 3 0x64c17c800711ca004c60b89e5022e23744fa85c30c4e0a44371879d11c61dfc46f83cf10fa208c329804f129e0dac41188df079e20d401587550f52147c03b4007800a002447080ed121e2392001c00f0006237400588e5001a079c003400d800a0024000800f11c6000c00588e5001a02445f9400d84ee2372005c00904160182003c009000a000c4728d9b04ed000e0048001001e000c472806711c5000e0008005001200540178b370f52003c471829f18ba003447088e50b022dd444e8a75076e17ec0fa8017118e0be4001888106ae01a404a88b90b9a177c01a8007003231c43c3800b15be361c5c188dd15ca) (ReplayFast.packedGroup 1 0x86170b8e000a000c8e500020014004800711c203b403f8c17003a0bea003c0050012000447080ed00fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000a00000800000a000000004000000088010000020100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000a00000800000a000000004000000088010000020100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000a00000800000a000000004000000088010000020100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 76, 87, 91, 122, 157, 159, 183, 205, 207, 229, 231, 234, 243] 0x804a00000a00000800000a000000004000000088010000020100040000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
