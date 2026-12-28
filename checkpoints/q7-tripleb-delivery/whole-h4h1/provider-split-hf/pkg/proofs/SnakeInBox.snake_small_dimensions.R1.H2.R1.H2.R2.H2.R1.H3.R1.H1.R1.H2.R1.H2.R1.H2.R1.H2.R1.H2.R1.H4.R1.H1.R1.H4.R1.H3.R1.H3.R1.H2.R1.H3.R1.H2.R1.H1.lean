import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c4b857)) (.fork (leaf 0x19226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de33c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb4561234)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c62cc51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc53897) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x18620c21803)) (.fork (leaf 0x1da2b44682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc4d82302)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5602c)) (.fork (leaf 0x1762bc5588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xbd5732e4)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1131a5) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43685d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x121812)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a432829) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023c470881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10616d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023846f8a1)) (.fork (leaf 0x14224446889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc8589310)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d452895) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233448851)) (.fork (leaf 0xea1942a835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e2744d88b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6384f)) (.fork (leaf 0x10416f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10215d) (leaf 0x1de3ac738e3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be35c69857)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1be2844f89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x122894)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xda19426845)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61cc31833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22e454889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4b893) (leaf 0x139842))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb6565234)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12223c46889) (leaf 0x13583a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434859) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235464859)) (.fork (leaf 0x15e27c4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec59893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbf57723a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d639c71863)) (.fork (leaf 0x1a62cc49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xce595242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0x104169) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844f89d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x85)) (.fork (leaf 0x1d62ec568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xba56d236)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17a2744a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xca58d240)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x16629451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4780f) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d452835) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xf21dc39857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2c45682d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc357f23c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c43786d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239452865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c4b857)) (.fork (leaf 0x13224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722c454889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb5563234)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11218f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc598a7) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11f88e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646a859)) (.fork (leaf 0x15e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865)) (.fork (leaf 0x1e62dc59893) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11d80a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a625c49883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1de39c678c7)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be3646b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcd593242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x20238460881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de3a473867)) (.fork (leaf 0x111197) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb956b236)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120890)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d452835) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11e88c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de33c6584f)) (.fork (leaf 0x10a16f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae34c63857)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd159b244)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1101c7)) (.fork (leaf 0x1d21e434865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xbe15c27847)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e470881)) (.fork (leaf 0x1762bc568ab) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11b806)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc758730c)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x79072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc05792f0)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c658c7)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1b235c6a8d3)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcf597242)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4e821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x87)) (.fork (leaf 0x1762bc558a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1722644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ce394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63bc758cb)) (.fork (leaf 0x17a2744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcb58f240)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629c51883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10f1d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x103163) (leaf 0xc3d802fe)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c436869) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb355f2bc)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c63857)) (.fork (leaf 0x19224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c457891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c63857)) (.fork (leaf 0x1922a444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb4d62234)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43282d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10d18f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a473869)) (.fork (leaf 0x1422744d88d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd219431845) (leaf 0x11f80e)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc35863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59833) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x5702e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbdd742e6)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3446788f)) (.fork (leaf 0xde19c2782f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1171a5) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1be35c678c7)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f42e83d) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x121892)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a232463889)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10914b) (leaf 0x2023c460881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a16d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1101e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x120810)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12681c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45288d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e80c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6584f)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10915d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd0d9a244)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10d1c7)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc60881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb6d66234)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1da3346288d)) (.fork (leaf 0xda1942682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc758723e)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61ec35863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2e45a895) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc2a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x72064)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbfd782ee)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c4784f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da39471865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1da3ac668cb)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63ac6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xced96242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xbbd702de)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xcad8e240)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0xfe1dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1762744d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc357f2fc)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1722a453889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea394628a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb2d5e2ba)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c63897)) (.fork (leaf 0x15224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x140850))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 5 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21a432829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0x107607262))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1d22c454889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb5d64234)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43284d) (leaf 0x12781e))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6789f)) (.fork (leaf 0x11318f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43a869) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d239c54869)) (.fork (leaf 0x13a26c4681d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc658523e)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e2444788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233464851)) (.fork (leaf 0xea1cc32835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x6704e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11d88a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a626c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc3b86f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcdd94242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0x102169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4e891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x114197) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x16228448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc5a8b3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17a2844e81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc9d8c240)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x14e29451883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b45282d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e32c4784f)) (.fork (leaf 0x10c16f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee35c69857)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578a9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1111c7)) (.fork (leaf 0x1d21a432849) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xde19c27847)) (.fork (leaf 0x10e1b1) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x15e2b45588b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3344684d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc7d8830e)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b23544c859)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2e45a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2744d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e32c6388f)) (.fork (leaf 0x10116f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1d239c728e3)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c69897)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x122814)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61b435863) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d439865) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1b22644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xbcd722e2)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d6394718c3)) (.fork (leaf 0x16625449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1da394668c5)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcbd9031e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c629c51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1111d3)) (.fork (leaf 0xee1cc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x105163) (leaf 0xc4581300)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11a804)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15226444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x79636f8aa2806b00d40f284d91559066678b8f190332291455441f189620be20f2c03514f62a920f1c76b157107864dd89bf157100d600c801b006a0d120efc96712ca037a0edc5771551068e6748cfe83432cdc308403b954a1a343c5403791c22aa201ac0371542280401a8aa48073269c5b289aa806b00d400c803b006e00e400d8a9f016e2a840d087ad129e16cc0ed81a302d2209c42a41dd8c9a190a0edc09901421832068cf0301e23c1204fc09f01a10766725832f1c99075e7688ed3138a271c07141d58f2a2a920e9c591153d074670e8e32839b3a440778e92838b3c8c0e241c7874e123a079c0f31e5907160798f2a833b067455441c1936626c455c41bf892a2c0c24640b795421e5405b41b9848606e20dec7590ea502de34c80b683731fb455540b795421b1c05b86c4836f253c29b818c836b16bc2b541a58ca6038a0d1c941068d06860c58941068d067e2558492833b0bf458582fe83373b442028ed283333c5c2598f18832f217c4378854832b214c5b4885081e73c9c0798f28831b063454f4193953e17242ea860c83232d6c3c5418d8c0e2d1c304418b8f2a16cc2f141899126225455c40d181a2038a0c3c88516d2220a097c12f0cb22aaa0c2c491155905fe41287dd10a505f633980de82db0cb419480e082d7221c5b2888a82d3225c44880e282cf284c44141639216058a0b2c361068d058e48780e282c322cc45b80de82bf3d147aa4107820e36520aec1071b25056e0838d9082b3041c6c74155820e363207dc0fb1955054e07d8ca882a303ec653414f81f632920a3c0fb194504060808c9c828b040464d4143820232620a0c101192d04fe0808c94820b041463f413d820a31f209dc10518f504e60828c78826f041463b4135801631ba099c0eb183104c60758c16825303ac60a412781d6304a091c10317ed04260848be6823f04245f2410b82162f62089c10b17ad03fe5e4811301fe2eea08ec113176d046e40289a282330d641a341178c46189455c411195561f944da8982821b369c6d48806820f36240008d8a81232fbc5f8857d01222aa2082cc7301d231d2080cc910cee324a07ecc8115ea320a07dcc9f01da328207cc5bb154903de62f8c5d15da30ca005c00b18b2311a005c11701f603ac60d810f181a04345fe810917da041c07c80fd0202041407b800b1ea63d445be400b80162e2a07bc0f7173104160828ba2820304045d840fd81fa2f0207cc0f917a1041e0838bde81f703ac08781030212042c6178c31183e30646048c0b18022fe45f38bd9022203fc07d8bb917762ed45d48071174d04465e48bc50221045e075810f0206310c6228c33022a30ac60c8c0b17ee2fbc56d8bf0822b30cc60e8ae7183d044e0898ba501ca2e9a089c0fb175104462fc8a9e81d7303c0758c10821f040c0868bfa8207043c088810301fe03ec5e58bcd178a2ee45dd8bb5175201bc5d3411182162f6a087c10917d10436086810b020e2f72086c10917d5042e5e9800317a904265f080e717c5041e07c8103179d03e607e80f9177d03f608080fd175d040608281011741041608281071ea23d3c5bd410780162e22082c0f7172d040e07c80ff177903e607e80f9175903f608080fd173d040608081031e9e3d345bc410380162e1a080c0f7172903fe07c80fb175503e607e80f9173903f607e80ff1e9a3d2c5bb40ff80162e1207ec0f7172503ee07c8b9b01f603f47a48f4716e503f60058b8081f703dc5c740f981f203ec7a58f4916e903ee0058b8281f32e4407bca9b1719002e54b8b7e80130024596800a81eb0024595800a81e70024594800a81e30024593800a81df002458e800a800f0024582800a800b0014564800681db0014563800681d70014562800680070014561800680030004560800281d3000455f800281cf000455e800281cb000455d800281c72a7454c8ab481c32a6c54b8ab281bf2a6454e8ab081bb2a5c54d8aae81b7002c545800881b32a0400540d7945a002a06aca27001503464108006819f207c00340cd902e001a065c815000d031e3e98002818b1f2c00140c38d12001a060c687000d02ee341800681731a0400340b78cfe001a05ac67d000d02ce33d80068163190400140af8c72000a056c637000502ae2d58006815316a400340a78b4e001a052c5a5000d028e2d1800681431684003409f8b3e001a04ec59d000d026e2cd80068133166400340978ad2000a04ac5670005024e2b280028117158c00140898abe000a041c55b000d02062ac800680fb155c003407b8aaa001a03cc553000d01de2a8800680eb153400340738a96001a038c507000501be282800280db001c281800480d7001c280800480d3001c27f800480cf001c27e800480cb001c27d800480c7001c27c800480c3000c27b800080bf000c27a800080bb000c279800080b7000c278800080af000c277800080ab000c276800080a713a4004405184e20012026c26b0009012e1348004809308b40004041844e0002018c145000900be0a18004805b0474000402b82360002014c0b30009009e0568004804b02a4002402380f20002010c0770001007e0348004803b00b4000401b804e000200cc0250001005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c67b4153801633d20a2cc4d027d03fe0a280ff184905166108c3880133cbc004413d9e5e3cca084c10919bd04760848cdc801704240058ce0821704746624109862204f40a98145021604246464311823a3322185c11d198d0026798800881e73c9407941999e2a0662184cf13033109c67888270860f3c3c13840d19dda0342180ceeb01a10986774826085ff3b9c13042559dca095212cc2fd1d450576740815c82b739fc0ad41cd9cfa073412c8e8a839b073474c42fd85f60bf473b82591d0d0bf60e68e9485f7398c17cce4f05eb38e4179ce2505e3384c177cdff04bf37a412ec10d1ba505466d28150829f368c0a741439b42050a12dcd9d02810436091825b04ba366c0868daa84bb09746dc425b84b6371a083cd6b020d04e66b48138824f359c09341559ac6047a091c2ed02aa097c6b081231ae1097e12f8d7e85db352c175cd3705d33484173cd0d05cb33f4171cce704af334c0a3c137197d04fe6318112826f087c12b8147027e3214630813684af095c658421f9896057e6108c3481232ed4048413397660242004c15f001204cc79d400980123d0a0afc15f043e04cc79c421f80123d02068c0d11e02087c77b40d181a23c2a130c2611dfe087c77a426181a23c2212ac2551dfa087c779425581a23c1a0aec15d04b23a3a0aec1cd1d39056e0ad82591d19056e0e68e9a82b3056412c8e8882b3073474b415182a205640868db282b309746e0415184b6373a0a7c14f02a204346d8415184ba36fa0a7c25b1b99050e0a1814f021a36ba0a7c25d1b79050e12d8dca828305040a1810d1b59050e12e8dba8283096c6e44107820e05040918d788283097c6c3413982ba04e40918d768273097c6c2412782b6049c0918d74824f097c6c1411f82b2047c0918d72823f097c6c0411d823a05440858c890285047612b8cb48227044c0a781410272321a089c2571965024609382550122047c089811d04c109164a78a9e83ff1fec124407f81ce021403f41dd81ca0912074c0e903b907ee4d889b303fe07ea170c0ef1246255216fc94f068906d607381b4836f06dc54f42dd93ea282c4f741758bca2cf42f54173954205cc578817485b71244556419183222a9216cc48d15590b5e24a8aac800f001c3e242d58dce2a8a169c6cd15410b4617c8aa8859f00043ea42cd93022aaa002c005104503d607a84e4845f000411742cb80061572164c0ef12a90b1e1eb8aaa858b0bec55442c385fa2aa215fc30115510aee17f8aa88573039c03f403381ca00ca15bc3df15550ad61ea8aaa85670f6c55542b187b22aaa157c3dd155505e60bc8aa0855305cc550416f82de2a82153c175154105de0bb8aa0854b03a432142a1930a2aaa14fc6cb15410a663628aa0852b261c5554293891e2ab2148c60d153d0a2e073856a8513184454f42838c0e2a7a13cc60f153d04ee3c58aa48253182c54f4047808e1484550410b827604a463380f718ba317c634861d1892313461b810b183a03e460f41298252311a0b8c171154109ce67186f519c909861308bc6825304a4628419983323c72138c1991e3502460488bf284ab0954601426f9df2285c77d426d9bf60b646fe426b9a661d7c69a42699c96244472642679a661d9469a42658e02070c071800501c1048e6b781231ad9098e6fd88991bf909361a28ae5069d06fe29d8a9e826b05a412680e282630d2c58a8344825f117c0a68432825b1a5434d80de82472a943db8a9e822b163c303410f837e2ab2082caa30cea0792081caa101d608240b84101807a05c207ec6ab0d5a037a07dc0e50a1503ae096812f1541012641389f910b500b6016804901b9002e07e826301f604040848c8f020a04c4091800b0206043c0758c6f18e2045409a8c1f18be17045f8413597ee302c09a8c1f18be30042f78a9e826b30646038c17185a30fc6238c548247048c613813501ee30ea098c13501ee04c461f8c57001631c2131c257197103f66668ccb04c632ec07e8cbc84c70424645814502a604f612b8cb6821304f4131812918ae04240988c4084c731b40948c51188d04a60848c3d18760454085c0ff1845042607f8123185103fe094826304ca0424085826101fd09960488bf484c709546024261953e2f0c29d8bc484bf35ec0038d7c84bb36d40028db684b7370c4158dc484b32a7c741894f1d09087e7778a031de106660cc8f19043e3c5a0cccaab03323c641148f168333066455641339e6a03d479b40099e7a002479f4131824630b40998255021e3022091c13104b20244091425984aa301a12bccad154a1abc65742039a66080c69a425597fe074c600425198ba317c318862b01c5093e6fa8e091c1637ec6fe8def16363792126c7e310b5092e000827b046e08ba124c9c51359076e1b1835903b6179a123c9fb13dd09162d885110a15090e413823b93f227ba119ca9f0b061824053874e84632aac4c18b61130908b646b8aa884570bac17480e0845312a4113c21f155508962498aac8447257c4b080de84431b1c550421f948212b4556421d953e182c10a821b8c2e038a092caa1029a2a8409281a702ed0866419883501bd085e1dc83b701b9085654f860b0136181a109c8d9155108464bf8aaa83ff18b43178ab883f726dc4d989b1136a038c3138629157107de76889b91da507d6494892f01c5) (ReplayFast.packedGroup 6 0x2441e882591d890cfe220833e82b30f4c220815884ab09bc12a41cd88820732185c133061505561e88154821b04cc1e88091021a37c20a1c3d10285095e099809104ae354a0a7c3d1029d0c7e1e8831e823b04cc08e44738266042a09bc091026604da084c1330211050604883d10266050471d411f82660f44048811e833304cc0488198843f04cc048821e8247024409983d102463852132c09102660992238c0910266095c6a6415f826602440af4147826602440a3413f8266024409f40f78266024407b431380160c4a188c00b06210c06137830081a309bc068430984de0c22130c26f04c10bfe13782fe86870f4c1a1434187a60d020adc44102b505762208e7102b911be1e98ea888db0f4c755446b8b6e16e406f41b98fd606e4554401f82e2007c0bb43d981c60e0c3fd89a885a720041ec422195420b4c5a4822088d32a84022820906e5119e69982011a6909ee13d827f01b911861ae834a833b2aa41ae819c88b3317c30e8c5c87e32aa471181d907e1114e0fb8eda88a3024409981470346057c1398cd087f312c41fc444f84da37bc6e88dd888931d2c5ab874881ff1eb438f80fe888f13645568a791549111641389ee885f09f41b0834682a70df418d400b8266054c2228ccf088610bc0054445823a002a221c3eb19750f4e74f89691d4104ce64080eb19050246048851f02650f461e883d31551110673a89411ce510be085810888132a8401e8439046704ac0b8417d953e160c11987490a6205f218ec1d30b1e0c72038c409135501be038806f050501ce1488073050510ae30c861b1571107645289f310b5106654f86150b060a2210eca9f01c614ac10e404f953e18542c18290806b00d40278032882f0df41228169079a0e2a20ac45b086502ce4fc80b28827216442d851f140605c20dac589036910365018854819b21540668852881700fc01944098196268a203c6210c3e2ae2202c28508070df4126402f805e03821e0ce191c62390c1e0440182d2038c3f2885a87970f2c42d43ff8dda038a1fececb06c60ef41fdcedb1dba066c7618ec687f3023c1ef43f79d8e3b5a0d9cce3036633921facd330ed234d21f8ce2b022738fc72a40ff8b121d2207bc0ff01ee044a1f7cdd91bdd0fae67181af19c90cf6725833d1c990fa603e822085ab2a8c33589ab01820b521f2ceb71d8d02ce5558a01140602cc55040759546041433a807487c7342c68943df825607a21e7c12d079d0b86053876303120b8455c43dd9a661db469a401b803605c20face4b03ea3932059c12b055d02963a780b30e9100de01b80a504250f6e3f489f907510f663ee82ce87af0a1c14080dc87ab14ac44343d39b2e06e46cc43d19b2e1fac6cc43cf8c8a0a9203ac07505a90f36122816b0a562a7a1e0c33905f20cfc735834102b60f021e4c75707910f2e5998858872f1d641cb40498fd201221e4c75d15710f1e7218e5880b301641c043c382d2038c3fc888c853f0d741a34299853201e414f43c1869a3aac1de8ebb077f3b2476d43bd86020bfc0798307027a071400443bb8eb6038a1dacd131a4d0ece42a8b5d10ad0ec60b480e30fca01221d4c21101760a521d2c50f01f5030e06180b50ea10e864fc87e900f7214c03d885a873f146430b85e8873b12ac149439b8a3a28244294227896a089a040c08100f617920edc3610c2a076a1ccc0bd017e03721cbc66d0ea10e5655082a915e605e211fcaa9047e0ca415f42fd82d21d9c17e4393839607241b340ab8a2603ea054c0a90156001a1c8c51501f50e3e04e80a7052103a634980e8871b15dc30a85e6837b19b40de438b81c605a43fd888c8713256c4ae80de870f160c3ad83858ea62d443a74383936a26dc07141ab954206ac0218172870300f405f814b00650dee55684ab0e4608921bccaad0956072c1124377955a129c0e4829286e72a84225812b02de2bec0b841a7834e06ac0704371811e0b421b7caa1041204840b8436b86d624ec5544367851a0a3c06e42fd83121d840b442fb818e03144d142f99cb2396c0ec8e3f1c4238aa12aced504a90bd67598ec482b33a9473c815885e7394473242f19c4e38ea177ce011c290bb66ea8dea84b737546f8415582aa096a175cd391a990ba669c8d528333066469142e79a1e348a172cd0f1a51057e0af8cfe826f04dc66d42e39982336a132c13719a9097e6608cd484b3096412f82fd1d4d096612c8eb484bf097c0ac82fb1cf5097e12e82f91ccd097612e82f51ca509760a082f31c7905060a082f11c51050609182ef1c2d048e08f825f1c05047e086825d1bd90436086811f0282048c6cf410d821a375a08fc265023e0bb46b2426584ae0bac6a74257843e0ba469d421f83320b9c692419983320b94688419982be0b8c680415f828e095c6754147826e051c66b4137827e04dc66141458df606ec13240ff81fe0512089c0ff189a044c10f8c64827f03fc09f815f189d0346068819886130344184430186020c221b1cecf1dc10d4e7668ee086a33b3c76f434d9d9a3b7a1a1cead1d810d067568ebe867f39bc0ae43399c92397a19ace471cbd0cc67248e5c865f391c72e432b9c3a38d2193cdf71c190c966fc8e0c864337e4707431f82a23782083cd59020d0c666ad8106862f34bc6a243159a62351a189cd071a350c466848d1c8017))) (q (q (ReplayFast.packedGroup 6 0x3f41a080de8ab30e0c4d680390ff6151e33680e28a772ab425f82d8842714bc0918aab0846109449c87e9073a084a299ca670235142e3368038873b0e7455644a18766146409a43e187c2038a236c01902e10f462a380de8247048c552436391122cdc44640ab8a6202aa048c2f301220c1e0ec8e2084bb0c1c0e2412394f2048a0acc53b06c504ce299850b09410246708850b0a6611b40ac83d1012204cc12e8e6484df14ec13743c19c2214ec1e044518a66142c22844758a7611d212cce110a1614cc236825885df3844177410d8a66142c236810c84af142c29982568657384419541d19c22074209bc50b026d0506708850b0a6611b40a0411f8a1614cc08f41998a1614cc0cc421f8a1614cc10f42658a160992238c50b0a6611c20afc50b0a66057a07bc50b01ed068e29981a2862714cc189400b8a66002c6838d1c81e714ec07941c58a7607122abce111c3115562998d048aa714cc68145519c22386a2a7c4c5156e0dd41a742239002088a2a6c205035205da1f0c7fb07162cdc4444123955a048c211841b084e109450983430256129c2a0810f06ee072c1f08957097e29a459289ab135a19cc3368807018a11ac11780dd01ca07fc06f8093153e1eb410d854b83420a422a4c9ed0275151e0ef8673134515164a585311105048e211841b084e109450981230a891266556849909720b5a2a2caad068604ac27e84a70a82043c1bb81cb07c2255c25f8a69164a00e44d68673100e08bc06e80e501be15c40da8a9e8a8716cc10d85ec87771d641dd45418256129c163412392ca0b4a058c5331c22142c08f82ef0a7a048a057c0af0162084229fcd3f1a160b9a0fcc1f9156d148e29183a485d30ba4093403180a200c4070453d9bca125229dcf1f14d23c82188c5331a0a0c42247cd2d091d14e62f38b310bd508062d98a9e83fb08040fe80e0898f12fc53484c68a6733e467d852f8e462a920e3caad09ae071a27ec4fd0685140e556850305b114b615b8af7056513de76b8e3f1d8e395427b450f8ff6143a292c4871d91148655589b50529146e17581548a2b0bc4179450f8a6a2222286c941069d051e2858a9f188e11640a3413f827e142e60e80f9183d142624b8df28a0f20b441780de8a0b2aac4fc82948a072c8411245018cea285403844ff874e0d0a27ec7231549130626b84c0827f04fc07b845918910a9635582a489f726a45b389aa86af03ac095821086930d5c1a444c586aa13121dec33712520ef227cc1271a7a3542115cdfb045637f227bc1cd1d6d13d61f881cc824f11b4093415588da055209cc46d02710c662368318820f11b4083411f88da047a091c46d02450ef61de80e086c73b0c0a88ec904de0d8c75b84751d6207dc76d442b954a29d4215402380460c6a012c323004a0c6a279c2691c6d0f8e6a0848f04d60f8a278c4d914f20b5a277ca0312d625a416344ed8a5e1382251c4a301e90f9e1f38ec289d73b4476989c709c513a633982a489cf29e455241dd83ba2cbc1c6446d9abe08346ae410988da04242728cd88213042467844e599c633946688b01199d138e76884111da513862dc80aa853f135c14f44df8b7a16fc06f44dd835a06a455b428b8ae20a2a260c37d0981135665e82e3154233b467783eb199e097a260c2750981134e53484bf1345041655185370209132e3d685b30521132672a8e5704d238dc17844c38e8e130a263c675142a268a261ca9f0cda1d14261412d80b604b2262c35f156d130e10d828889830d641a7410595461ee408241dd8aee18542f4412d825a077215fcd3303fa34d215dcaa905762b7415f4343955a129c1494315862a347c69542e18bca02842f1419183221364556415d8ed60b820a1c15d0685049e0938142823b0474678446d821233ca1a1c46d068505462368ebc829f053c1e881511bc512ee0a78dde892f053c6ee420d841a1e7c55044798fee125a111c05f04450dc655484b106e10b4e41282d2879b0df41e6422b913a08ac45083bc8823104423c422989b208a4519822485c70c2c17140cd9402033225bcaad042e0a4a25ac51910b112ce07280de82b739ac0ad44ad8a6e079216ac96912c60a4a164c933059101d603a82d501c512a61d583ad01b90d0628680fa867f0cfc1a044a1828e057c0d183eb199d11be72a81cd88de39a40e643ff8de20ffa24fc71f0e3a037a24dc7ad153d125e1c487db059d088e11187e1059d12566fd8b1b1bf90bce179815883df2a840bc8acf02ed046e509811a804f07a401381ee8927347c1358d271a79124676d82fe84cf34cc69a82670ede2ae2247cd431a3e349a246c3831355122e1fa83dd01c511e620780e1138a11e2244ce6b1d92056c243c46d1d75120e58382c289031eb43a442cd859a2aaa23fc7930af6178a166c2cd16920a5223ec92f070611ee001833701c111e600180e288ef200c1674453841207a2220c2631c09070e4a0834e8377338c67281bb0386038210dc615043509e654f8129168209e21fec5370251071e55684a5038d0de655683fd06f2085a1fecaad09560b5a1c8c5bf0d2e14c41c843d389560b421dec0ed01c509be1de826f07f90ef6555826f1d960d8c22983bc878309bc22083d31c16386c70283c0821704cc6688aa3154232f41f5810b19b233b223ac26f0779096622083d30266) (ReplayFast.packedGroup 6 0x1b4033806b07b1081e0d4820682a3054476443e78b662a7a1afc1ff08f50ace1598b21056909e62958278805732f45508aa319a20fac015433b8aae1102199cdef0049006e5528a79154a006c556833305be13645564333942625a41d18aab13f2157441343239c963934199833b156d0c466f282630a7d0b7e55684bf021d032e06780ca8583355409c408387ce0fb404141a1843a086c0d041ed899e0d7c251419799da154a0c0caab074611da0a2c14519c9009670285568037006c5568a791549006e509801b154a2d5453c84d9004a157c54f411794d23b4c0eb898f0b061d22028c99d06c500962618aab154204ac41382090aba280c23b83ab004a00f40b8814b05dd00b608b83828057097c0d14025894e0eb425483990396021403f850303d207cc0e98a9f14d21c443af87ad0e9d00760e481cb01b9006e552802d088e065c00d896912c6043a00dcaa509862a8450988270aba280c23b82d3032e00ac22381ed094e04ac54f801b154200ac1f58cbd1866051c0d18aa5153e111c0f684c31426209c2ae8a0308ee04ac25382b51d620b4c13181971cc204fc26a855303022a841be82c1068a0c8c012802300a212a400e81a700320a9a0c0cde5030216cc413855d1406129c550812b0f5a06d407e80ab14f2127c1128429039612a40a5846c83030d1416f8cbd08e6042418885551a320c5468a848f06322a7c2d98a130aba280c2538aa102563b0c7718d1f09261eb46ab804f0272105c0a7806507ea29e40eb8f0d044a072c6a484a90a86052c0c08dd0805b29e4556401b8b66209c2ae8a0315421eb40da80fd015629e424f82250852072c016814b0035065e55281ed032e157c54f4197904e130c2538aa10256284c2ae8a0308ee0ad42428a9f05a6209c53484a7025616cc3d681b501fa02ac24f80df085219cc27489ab0e921d444e385830e6a009c208415d86da128204dc96708d6209c49c81df01fa144c270840d032e218c53a8a77112a0db4250857705c205742f4877d01361d3a250c9390941157e169896708d6209c0da81df01fa02aa0dac71f036915765aa89ee83db2aac26141eb83d62bc40f6455b940608c21dec1a305cd00ae5528aa30d46284c177401d805612a41eb801d06890bbe0828a9e8557392c726833d077900e633689c7007109c615682ab0551088e2c18222838b09c40e2422b85da08ac1774549855a37421dec92f0779151670285571c55150e71b8d2b07c6355409c84971a4e34f41928df31aa2382409385511bb20cac29fcdef078114ee68a84928a5b049c68a8d510927347c2498d270a7d148671f846e8a2f3544093425398662a7c62384590331056672181cd06720be40ad814302b108be129822e893b12e424e82248947082c25142c79556129c095844b09520b1a280c96912ae11d6555844b08ed0efe1a68487077e11d2121c957048512860b484a08993146442a44c392ae2d54509824289372ab42548342806f1fa451e8036860f38b471f84c9060e3952103c207055103ee26f80df0a6203ea169c96505a50a96323866705490db633689c71349083e107836d094511de2a08aaa884f0d9455b442585da0bba211c7dd08ed0d261ba8348883708642a2407580ea2a942d98a9e87d306fc01942eb953e252c2c7829084b309640e2825504e10b3e28b861702e901d603a8a7915490a6616782ea810714b4555407580ea2a840ea8082844307fc0714083810614bc2a48aa50f5a2a7a041c939155a109421182d9097e29a41a18aab12ae01d455089fb084e284c0418a13084a108c1a18aab155a255c16c84bf14d20b3c03a8aa113f60a4c11382130aee2a9428e8543153d020e2ac851701061a64552408385320fa4110864d0ae201f4041821902ea0f3412641238e3e048a1f4caa10a2e0fa42f6440b96a2106a175c41b043901d603a8a7915490a2e128815502660b9c175407580ea2a942d98a9e80eb01d45524181807e102c0c082a682471634145407580ea048c5558423084e1094509810f13ce126c2128aad084612fc087449b94d20b3c20d8345093611ee122821c853b0a740b94429841a04ea20cc5b3153d0fce49c87e910a50d064a68947038101d65528a7900e90cde19e80e1015b392c19b8e4c80eb2a7c5528a1302461094211810f07e603e403a89ed14d21eb44f5813b14ee29d44ed878f0f5a2aac4ab841b059e08740568947100210a2056c7ad1556255c167821b043a2cdc4a38419051207042ac8589046226ac0568340885307044d6441b80ce01ac2ac421d809e087220ac06704390bee7258e4d067a11ec0fa42cf80ca01a42ac41b58ae206d203ac0751549084e55587e70a4107f63f08801059d01d639080748197032c1b140758a5e108c2128075044e0a4a03acaa5084a108c091807503fa14bc16c8a691556255c50982fb012e1c7410c82130a562a7a17dc559153e2d6407c8583044701ac034821b05122cdc027421380ce1c7404b80f906820bec26141fd8a5e0b6425f8aac811334cc0fe8d3480eb2a94212852f08460b640918aab042615dc044822312ae2a8c50986a3154629a45ac850100e9088e2978423084a14ea044c4250846084c2bb808901f2048c555841b084e10a45098415154a255c29782d90e3a29a410c85590446016c29342238446127a293c5270683)) (q (ReplayFast.packedGroup 6 0x60c015853b05ce04e424b8df31c120cac0c7826f07ea0f740b5894d128e099a137cdd105d237641378d490a35092624581d705dd07ce28c86170bc9063e1958de51ba22a841f58cbd027e0b8c0cb8d1f08e6042468c8d2b07c604e424b8df31d622aac6248d490a2e09240f983f507ba119c2714183831e060c3d586a3085205da144c5b3153d092671b8d1f1a26349c65e84730212346469583e300160c546e8831f154234f417785171da637644e389c5051609ba0f9ce37062106f60de8a9e83d316e427d41bd8a7e01d42808a13154a2a840de80970e3a11d44b4855d109e21241b180c501fa03ea0dec095154a16cc3d6850100ea2aac1408aa1037a16cc49c8a1308fe213c2ae896908ed06f6253812b16aa10a41b98297055a00fc1638347039600840f4415d8b66100a037c8b71166058454f87ad00dd0256552807509860252080c1df1336267407f4095812a2a840c08500812b0a04280810114262a94280853f15422a7c3d68711012a22cc45b858f14ce03f43a784490ce6058428384df0a460eec3fe80aa812b284c55287111542140403a853f153e1eb45558281104e08242348477094e04ac1d683ab056a0e640498ad508da072c042841100fe02540f9410195562a841048477094e04ac0ae84a902960402055caab08ee04ac4b48249056502560e9875f0e9d024e4b4855d13e627f454f87ad0e220e1c03b8093012a05ac20b8169129a251c59b836307c20f2440380c501fa0e9406f8673063502564b48711015619b41cb89c7082226a40e580c5096612a2049c7110f5a16fc0ef855d13fa27cc049894d128e17ec1e4838481271eb438883870a7205ac2fc80ab030e031426f4077953e0e1c0498095037a14e40b4894d128e2cdc1f082890c4601dc1d989fd13e60f2455c8a590e9d14fe02b85008a7306f40b54533953e1eb410e4527844e0892280caa514f22ab2250c41b07a322cc45b8a67100a0f4219cce090655094e71082f080e701cc54f415998662a7c623825308b2050628d826b040502460a08090823f02c408f82b702b109be6e884790466120412b8e43039a0ce417c8eb7067e056c243826e830b2ab41d184bf03090666101819904d6146a212c2670a3510363f48476862337441318dd91c120cac18842ef9bca347c6e8840c85032a9455186a3143e0bba038c74900e21d42117c281045d08ce6f28263084901c604e8070828b0f74233814483eb018c0fa40af8a5e140c11282d91556089c4b487e913f202bc119423b904e1282119c5070475030e104823280e326ac03880c301c502262458003011100c6001803080e7252c039403794be00dc2ac42838b120a0a1c5c26b05d1015e03a805682d705a41c5852b02d509461fa8250853b12ec6f941fb853a07ea205c227147a0a4a0acc48104ae0562079c227147a0a4a004c0f30011019e205806680df2a7c2c7894b00de03ea27dc9390a2611fa277c0f704bd13b66f983ed9c1211aa02bc05707da136402b8aa514f20b7a267c4bf05b1132e6e88478893b391472c447984b6009413142039a16347c0aa41238b6e048a0fccd331a6a080c0fc4145828a338a18cc37d06890a962dc80550a4d088e1118a9e8157259c38b82a480bf20a42d880aa80b7016c02f8478829f0c640a74107820e053a18fc319063d04f6083831e81e703cc09e432b8aa20caa240c5511c6111ae2a88e2e823b04742aa41098212155209ccd570271113667785528343068454f4441893a2ab2201c46b154907f64ad81fc806f00dc55443f18a9a2a821c8c6a109d90c1e2658a9e825b0154096408381063b0a0f6c44d03d90b4e2208aa4857b20a41c840e98e3a257433980e884af0c1c1f84031805200c202bc057154a16e4509801b154a015c533880505a616dc1e8409b83be133a02bca1300362a9404d825700ae015420d8a9e84af0b4c40282568137026c15e844708050ace1598aaa844319cc240415d839602140f4409b954a006c04d85b70b72077c26787870f0a284c0308a6707a219cc48287488137284c5528aa10036130c55582d3100a209c49c8a670246095c02b85130a4e04ac04d8721155a129c3bf82e1044225a428084ef02ba0ac204dc4c3155624e40958a67100a209c27d84c3155604ac4b48963155a129c280854109de026a27dc55d135a268c299893914ce130c5558805104e15744d68a790efa280c0618aad014e13ea299ca79140602d417084fb155908862ae89ad1346280c05a82210569026e04d82b089f7038c25381ff0569029e2bb85870bd2029c3a744818b1e1202270c4a7052507ee0fd83830aee14e21b7c6730a650526550814906dd095e533825688e3052c0a480dc82ab11c40aa429d8f321e3c0e0429b937a3b4a12bc12307a1058e14d829c800b058c1c1800501c5049e12b812688d71c4423544d5894e12a4149441b900a106a039ca9f0b1e299c027829100e60e0c27d89ad0cda1ff410d43df894e0f7a267c5070846037a251c4a908ed0b960d182e4800b1ff43f380048217042c2a9449389aa154a15bce070aad0ac655582b715e60ac2247c7a5088112161eb840288db0eb425483d7070111ae3c9844196aa04ea208ca6914be140a206c2630a850c6e3a9875103a629a418d406d872a05e4075821080d730cc65e8aa1153e311c22c813280cf) (ReplayFast.packedGroup 6 0x1052093ccd115462a8465e812683870a140e1401b80362aa2027c04f05df0e0c037418383062a7a174caab12ae0e0c07187e50a0905ae413816a85a329e455642cb8f5a163c05242359552023c255823485932a7c30d89450521049e1f5812685773b4427583c5004d0ae62568aa280bf1ab402f42b1886e117c21941c386fa070a157c37d069d0ab65af8854814f2a7c4a580a6854b00741db810e813b1d4404e874884e7259413941a5834a077c509821913dd0a8649082c8853f13740bb429b850a0c6214bc89707a902be02d80af15410a2e0dc840c85132ab41d784d705bd0886110885a850f08241fc40c78972031a099c45102662a8208ec4e1155902ee08e8ce3021211cc65e8cbb15fe339203dc07b017504ee09d812684670f2c20941b580ba08ca0afc15f0369086e26a8aac834b015410d40db81b606920c7c1cb031d062e3ca818a814f029c54f40af84ee02ba0cfc19f15590a062678aac84e722cc2114059850e0162091c8b7024509be04681dc847b2aa411e83290575007e157801f02ed09562978227146a0a4a11ac23515510946556801d0739093e1b3829e816f2a84500851d016d092644b82ca805f0534550401f803e00ba11ac23505a103d626880f4846719941e7422f82d2209c26483b084432cc442b421b9426106a0aec15d154905be55082090256030c57d816e842725a41d38a130889083e0418aa483330664128851a840f0bd412a41e99cae07320eecaa909060b120decd131a5a0f8a0ddc0f9068906d609f830b19b2065c29d41b3840e2a8209acaad094e0e8c149402d953e0e0c016852b025102ee1088295017604d20d8c897096904ee10f838a810b021409d41a58ec60bf20d1cdd10465063e04382b882ab338c67281bb154209cc55181b302a9062e550820d025605c20b0c39906ba0d1a050c82714260282061c0c31541028e550820908110286402894b1105001e05080a3000d049e09f830b19b2065c12f81a30a76342c68f8126827704ac229409b82c2026a08acaab13f6255c08a40ab899a02aa08fc399068d04565558653136e08c2062c3ff0dd5016e02d8a791559016e54f8a79022a0e9c55589fb018a020c2028115050a1e5418c80f9059e0e9c555837d069e25040ee838312d208c4329864d01c606d44f5805b01be04b429840c58106101408a8285075e0c6407c83a715560df41a7894103ba25a44fd8795059e2aac1c1818f0462047c35885110f5a04ec080849f0452031453489df1359047e46588c503150456142808306fa101418c834f01f225043ca82cf03ba1e5407c811f022a2aac11389fb12ae063e55583830542084c0d24183825208540164181927214740ca415583620382097c0e901bd01fe0e5807e823f129c1d385b30f2a135c08ac2930f5a14bc16941018a5e04ea063c4bd156d00b64d889b3005902e6072849e815f10fc09740ab8876083a053c7ad0229025e14d8ed08127225c1e6408389b229e4556407589462aaa037c9ad16a226a200dc01b09b2140200dc01b104d015e533822080372a9400d805700ea020c5018a130aba22dc45980fd12ce01ba03bc49709d9015e02b85008037209c140807708c6140403a801b0106280c5098aa5154228e42ae896912ae2aac225822f094e0d0c1bb810f0562072c1eb80dd015629a418c80e501f22a7c080836d012501de4138076812b2aac4db80b9046101de28080750036020c5018a13154a28e42ae896900ee12fc0874093844608ea03bc0750036284c0418a03154a15742808aa10502255c555844b14261574063896914723b0c7868ee3021e29a40498d49154239841f58076812703f40ef805f153d01de02a8dd112ae3ac465e84730212002c54f8c4700ee03fc08080f71a1619d44c7836305c6345c0158ed3112e22440cb83151a2a122c09e82ee80ef1c4454f87ad00ed020e041807512ae284c55289f9104e1572033c95700cd020e4138aa10502025429f80750a02284c552808308c6024c6e88477014e2a841f58cbd186604fc17181971a3e11cc0848d191a560f8c5558d490582125c5098e6112d204ac2318a391e1a3b8c71b80ab0302342c20c8a9f08b2311c035853b0a2e3764127811f19a21a8c1c88183012e02bc24f80c5098d047e09f82e3032e11cc0848d191a560f8c160849700160c5418f8df506420cac7618eb11556055412d811f07ea0f74233849509c60f020c0c403083102ae3d68a9e81270a040418aa50a0214fc51c8419153e1eb404940a794ce2a7c2c78aab02560acc47a88f101560db410d8306812709d4232845715562a841be834f01260ab41b94093841a081416984c50a5e1102041ce6114262a9428080750a7e28e47868aab012a0a0455081bd01062a8404a81bd154a140403a853f1556060423b812b0566284c0f483d11556024a041cd0b030211dc041812b12d20acc053852f012e1c743bf850314d207fc54f8d4909422a841f58cbd186604fc17181971a26347c23981091a3234ac1f1800b062a374418f89391d623b8c144838d03e60922053c939142628e47868c33031e22cc1e88a67100a0dbc2dc851303fe0db415280e305c21df4053418f942615744f989fd15422aac09582631bca0fac65e813f05c6065c68f84730212346469583e300160c546e8831f064e3ac47718e370512)))) (q (q (q (ReplayFast.packedGroup 6 0x2aac253818480af041c02b809a811b023419681dc80af127c02b409995421e542d981f301310bde71f82630a89021e04382f700e90b9668582e502710afe084831482ef08343ca817683e30d640f840b198662a7c62380b084cb30cc132415583b20afc55440ad9a160cf405682bf02a90da67588aab155238841588e2b066a38fc19f834102b60da4292846f06a60ebe7258e4d067a0c0449783af00110bee5518a9f020a1a8c55242bf87220afc17d42919db60a42163ce61070d04e61638138846708cc06d875087830cec71541818fd228240c043bf84b60e1a058c4590161046613e8118845711bc0f4833d04560bc20a2cd1f1a4e13e40a282e687772a8c55286a3020a2a7a1d9ce2100ed0a5e4a58296819b251c06643a9866211bc19f8eb706a63b1c76e83a8852313dc1d5402d936626c4016858305210bfe77182fe87633b6c13043ab84c20c241d543699d620da21d7c25d09d612421d4c30107510eae12e8008826f03dc221813686d33adc1b44387865e0f1c19f83868753002417f825c86d33ac4555836907f60bfc12e800901a20d461a9835103363b0a1d2ceb706d10dbe6f28263064d0d46243835086d3121c76543419c8a396a19ace4306690c5e7218e5a8017002c18b431580160c52189c31306290c06786830086133c34184425d9e1a09720c1c183153d0cde0ef8336864b0c94555431986de2ab2035c06b153d0bf61b48aa885f30c6455240f5887a03d2158c2b104b5088609f8220832f284c2224137826e065a062cdd101890a5e14b83c280ef37446f2826300ed03166ec80c484ef38dc17c82771c850a9671b8335065e390c0ec8e21061509de13b82fd0549060e1a08182853b0d04016415d82ba2a7a12dcde5053a096a1cbc7ad05050cee6ed8def06750e4669a87691a650ca623080bd0651096e13183ec84af3744265825b0549073612b81cc87172aa471181d90a290e1e0ad8f0d077d0e1622d83af04bf053412f4291880e0a4215bc2b71c55046e4028a13135a02d408d4373804a0a92158c29d05610c2e6ec830a86e329e4556436f897e0e8c16b430b84e60c2a0fdc1fb155901ae3d8806a8227073471b811285630fb422782b084d309a471b8e3e86d3023c1e941c5838a342c0de435b94f22ab425f84f0862327944eb8854819f033c188421f874e087a19bc0df01fa13a214dc4d705350b8e1718aa88657376c12d4325887211da01dc03b154906ae550814d087e06aa12fc43f04bd095e71b825686430ce417e82a0863316cc3c7848e86170fb415882fd8a7a37ba0b7c16f15550bb63ca8aa10872062a09fc13f032e113427281e282ab146c0aa83bc85cf0b94163823685c70d741b84265953e311c22c826485c30ef4221813280771e5401d42c79a3e0ef20fdc01d036903de07b8197089a139427740e18626038209bc1fb026d0ac6705846a854b382c24042a19c160caa13bce090901020e25d808284e712ec6fa4251892e020a09ccd3f027108de69f8516817702ec68b41098212345a116c1091a31002e084800a826704cc17342218266345209fc13f05c5082e09f830a81ef03dc17141dd83ba082a021c0431551087e13b82b082bf0a94556413b82be04ea0dac4ff1559018603081b48423152c54f4207802208da083c82d04e5038618a80e1020d04b641a812c83f703dc185412d8a6204b20e2cd1f04d60a120b2caa502bb1eb40ae404d8176342c0058d17062900be02d802e803f013400f414189ba0aa206bc94701ad033630d82a0816f087c0a040999542026405b80cd01c5021613e8164802b0054006801d0109070610381c4820b041455140a9845a027e4a0834e813314741704007954a10b4147828d09b629e4556801d081609f43f489db13d60884146828f14f22ab400e84db085a094453a8a7704fa1fa4210843113ce276c44b88930686084414a83a90706070406d87a1058e211404c81c107061fa43bf878703f6011c08186b30152001c1164099870a027c04c822c858f276c4f583f2858b2ab426b82d6856f009415b853d05d904a6554812900390a2e53c8aa4846f2aac00a823684df2aac0e5801d046f08dc163424792ae091a0d8c939036107c6554808703e1082e16182c5128206e442c40f5895e082c1ad80f484bf09f426b8432846b2a840bb8a030872111206cc43901b104a61b4823481c306f416040d9874e0a2a021c16d04de0382001caab1c96393419e833708fa000c02140d78f1e1e6455c40d586ba047a041c321064a14f46f9406b87fa2a7a015c4d704bd005e62380f709260c645528017005601ac0418c4701ee124c18c802b05fa2a92041cd0b1a26352468f8d270a2e34f454f85b303961ec429786a305a6020c06c8a770bbe175c2ee8a9f0a6e286433a86eb025209144a3824d04ce20ac13d80d501ae215217eca9f0f62057204dc1230135041650d810484bf091419441e3827e097a06dc8951126036c0f182fc802f003c00b801c86db0fd41ee816982d213242004333835e1baa156c1b1112e1464156432986ce0932141ca9f09be0a0c06f431b9a920b0218ccd490a590c464d38b711349033628e80cc85eb2a943d682d2850b34ac6a040c59bca098c19940658d1a0312031c06300c907be08a80e280872a8419e80ad0556069c02181ef055203ac2ad406580ca) (ReplayFast.packedGroup 6 0x2a9203bc0d1155207647118aa50042049c261826303ee3b0c7308e371866082c68582bf021200dc2978dd1153e311c22c85b3026237941dd8137037a0c7c19381d1065e046c556839309ae0c6c68f8d4900ee1eb41e3815b02860d340438cd1007632f400b8133018a13d40a88edb01320eac28d81070061021e010812703ee3b0c0688aa903b238dc0988e231866082c6858109153e11646238aa5077604dc0de803702362ab418d8077078e098c6f28dd1057e0c7c19381d1065e39840ad8143069a344c2618d1f1a4e352426b8b030b6614bc06c8237018a13d40a88edb13f2209c50982f501de019c3ca83eb197a021a083c1a3020e3ae2098caa5153e16cc0688021024e130c01b852f05162ab426b81c301ea1eb454f89f912ae209c50982f5045e0ab4098805705de074c534880702a5049e010812709862a92098c2110baa174442a886b10ca0632093c289023729e455241079c6e0e2a04cca13104e27e41c883dd01320db2078c525052103be01b852f15421e5417a8a9e81a32a94010820114ce00dc297882713f22a7c07a87ad0b1e252c17a82cb032605a201bc037155a29e455240b5838e2a7a04dc67514361baa01bc03702ca2a7a046c51903b900de26c8021006e2a9453c8289098501ee1cb8a9e806f209c010808d155224e41d087e914262a94261895713f200dc0da8a9f01ea156403d8a690a4d0236509882700422a94261895713f202340cf839d14d210b402b8a9f01ea05a404cc4170a19023653c8aa4810f342c61981e3077a388c1318de5004207dc7618dd10332068c17882f31d7200c413080d1001209640e0836d01123abc4a0823e80e724e454f8957104e284c02482ad01ea2184177406392ae284c0394057936e142a01bc959147200da01cccbd0442342c0a2812680633b0c0fb83f680432aac17d805700c62ab40838aa10896081c54f8aa50b66008429781cb04de11c401f818b05e9008617d805700c62ab40838aa5153e16cc08d809b14263b0c71b87ad15421164619820b1a16042465e813f037a344c1038aab08960fac09584a71d620afc26c8b5514ea06d414984410a06104416a8ee3075a347c6938c4701ea051c09c8133029e02340188e2100723524173808303a2008402f8a7714263b0c55687ad03da16cc1028429010e127c0788801016900860da8ee31cc2140c55684a705260f7c15d802102620c14725837d077d021e7108aad097a39847588d0b0646031c2a780ef04ea37941b781d11a920b9c12d8369070e0cec04b842480732ab428184bd094e0a4c1d68441154207b4225812b08e2086c13d83f1007e153c0d682a680632aac208844b0256129c120835901320acc13f81ff0072021c07181eb00620c0a046caab1552023413d809882372a94555858f12960c1c30c87ad0b662ab426c8a7514ee0b2455684a70526089409a896914d2046c5098805034207840374107820e14bc5528795153e16cc17a41918b660bd2083caab00c62ab42538107074612fc16d41859402065a083c063155a13645528063155a2aac2538a77153e06d428182d5025a1eb42d986990f2a284c17a871d093e1c7c10c880105ba02d6269806f016a1d1c0d08211137e10aa06ccc33188e099417040cd8b661e541674099955612c41208359056a0d3c01c835e811b2aa412081f080c729e4552405780ae018c5558aad0746136416f406394f22a9202bc447153e03640468aab05f60614552805f1cc224e4413809907d62ab47718dd11866082c68582bf021211646238137037a0c7c6898ec31d62352468f805705821eb453b80f5032238dc1288cbd028e0b9c6ec827306420a9419f80631ba230cc1058d0b057e042417d8a9f08b2311c09b81bd063e352416082511a26023449c80d9104e2aac0c28aa501320fac5568191197a051c1738dd904e60c8468f813300be015c71b80f514ee39842d98ee31d863ac40ec81b103ae0e1c12b851b09161f8c20e8a750199018e710830b00c60e1c05684791c5609dc71f810680c716cc7688ed3012e075c4e1806301ae07ca0d8c939036223541cf408d953e2a9407a84471c463744619820b1a160afc08482fb153e11646238137037a0c7c6898aab01b206145548aa5046632f40a38aa107d60b9412881d1155a129c4138ee31d863ac40ec808d14ee1eb42d98aab104e284c4a58a670b1e029c1758619049225a427e81b905ea21ac0c985d10621023671b808d1a920b9c18582c6811b2aa40eb84eb112e146404642498592299c40288271426157408d806f13fa07840d042338b662ab4253882714261e5450084470aba0b5429782f4830b29e455240f58b66099a06cca9f05f603d406c8a79154903665558aa50b662ab41d384d7094e24e40da82c50a5e29a43d682231426209c53b818505ea026420b820d0f3204ac0a680d90cda08ca0eec61703b9071e30b827881eb2aa41248aad09ae2aac1d3810f038e14bc54f8aa50b660bec24c84bd05ea06440c2820d15420dd4095814d087203d414f42678f5a088a124ca7915490776295824883730b2c14b40cd9a6a099c24580db019906463d685b30f2a1a6450082f50322084c27e4185904e16cc55584d7074e06d427e839305ea143404c814d064a0bb40dc851f13b60652083cec31d622aac0ad852506a60ebc1d4409b955a)) (q (ReplayFast.packedGroup 6 0x36408381d90765012602582fc80870d1c1a48426807f2aa425582c2806b2aa411c82e2803707a400d825280630a3c0ab80348017002c18a826b1a160422010caa10872030a00ac4a70029000e27380ad0512000a002c3a70239000e0188aa500062a7c4a585b3007200845338123016a029c04c85310712015c2ac8867000900c601c8021154a2aa40188003153e1eb40314031815a00c407c81188073059454f40378a4a04c41f28133006d00be024802e806f0974004c20f001100be1f78e371c420c5c17b4023808e0fa200dce3703b2148200cc49d04d20d02001c00306e22a92001cc33041602b40188e6104fa135c00d826d06fa130409b81bb155238846a48355006e0a247618aa5007e00bc0ae805b015e087c6858021154232f45aa841f1d5e04240fb83eb027e2a7c6238147037a1eb422c803905820064668810d024e0fb4001820d03b6040468f80b10a9205cc0464003815a00dc1448ec3154a00fc0ae802103ee006c01884d709822aa4017821f1d5e398471b8d491866082c685810900b632f409f80e1037a0b040578147153e11646238039010638841368aa10032043409383ed01de0cfc1a68cd104fa0df420f87ad07d6279c09b83550376049400183c702b61494098800904ba0ec476b83e508de38fc2a280f50a9209c40b882231a3e02340e78d33016d006605680310036135c55284c1155200fc0578a9f04fa0df401787ad13b6279c4ef8b5502ba008410f8037051206ec09b829b0cea008c01880ad0036130455484d7154a00fc057802f00b6107c33a8a9f0f5a0edc4ef8b5515420a6c021801d003205cc09d8536808702b401b8289154a00fc0ae8021003600c426b84c1155200bc10f805b015e2a7c4f3841f0efe09f41be86750f5a277c0dd80430f1e19d454f87ad015a276c4f389df14ea29dc5aa8aa10a5204ec0bb80eb0462060a021c07114d208a41ed807307b1008e17a81db0202010c24682ef070629a4403822900460a5410b87e10171010e30b852900f205d201fca9f154a054201bca791549006e056803f006209f426b8a9f12d22a940ae8021006e0a241f3801b0f2a284c4f580990f5a019c043880100de0bbc1b189b7010211ec04f403f953e2a9401b80ad09ae0f9c00d8795007e13f417a403f954a00dc05684d707ce006c3ca803f073a14bc17a403f954a057401b80ad00420a2400d8aa9019a1eb40748031015a135c1f3879504fa284c1698067010e04540a9871f04aa1f8409c847b071a15dc46080a8806f29e4552401b82aa00c4056827d15420eec26b8aa502ba00844ab83e70356284c1c289db00360e9c54f80670f5a00dc1ac84ab069e091423d8299016a03b43368a69009e05b4021837b100e0c7404a8752806f02b41dd8aa502ba00840aa801b153e1eb40188aa1070a09f45098067197a30cc0a38d4908b2311c01c83a71d5e082c09f822d1a1606f4160809103ee135c1f381ab1d8637947308e371552388415880ef067e0d3468f803701e22aa468f8031154202b41dd83851d862a940ae802103ee055400d83a71d5e398471b8c33041632f409f822d1a1606f46a480911c4237940a38a9f08b2311c01c82c1056203bc19f834d0f5a026453a8a7713b627b426b895707ce07b40a6843f06aa01a40d481ad018e0234297815f028a10a401f817101d60a7411840699c422aa46f28e3702e6058c2a48dfb07de151471f834102b61494098800904ba0ec476b806907c903c61a7824508f602d41c882ab0a360f1c0a7815b01e102360d6803103da06a406381af153e00844ab822907b60234174401b806202b413e8aa109ae255c0f6843f029a284c1c2825f021e117422a8a690972019c02b854f035205cc00d834f048a050a0aaca79154902c671b8c330416042409f80e1037a0b0404180ef067e0d3407a8e3f0682056c2928131001209741d88ed707ca11bc0f4815501620bc20a9ca1300ce07ba00dc3590546006a0a8caa30d4604120a2caa50f421e3c1694143953e16cc29940ad828600842618aa480d311bc0568e2100d1050e552815c81eb0cac15b40d181a213cc07a4069828a01a40a1414f9bca0f020a2ce21155211bc0fa81439bca08aa09dc33303c904e610c81fc826b0e941a8811b00120974096813503363b0c1f2407980f21baa09bc275055d0096131802482673b5c099410d954633441f58202816f04ec05b8ddb021904d676e82fe82673b7413041319db60c22096cedb05fd049e6ed827282373b8c180410786720cd207ac2a1066903be0e8833481b30ce419740d185420cc2012c0251c5900b60168a9e807300e455040c5893e0cda04cc0f5153d0246070836e810f1e542d9812d093e0bd2021c23d008501de500823a80e72a7c3dc8583044606dc0dd40318062059454f40499c6e07641e3403798662a7c6238459026500c60108127154a00dc297807700621eac33a8a1b1272255c4138049074229d453b807114b2062417c8a9e8063008409381f71d8630cc1058d0b021201dc0c08cbd027e06f401b8087155a0c6c00b8dd11bb209cc0688073018a09dc15f831f04a20c841528e6102b6050c1a68de515422a8c1f58cd11a92347c55284c309ae0e4c1318e37153e311c0ac8459034607340a88edb075600c475c8099012101ce0108077154a049c039408794f2) (ReplayFast.packedGroup 6 0x3ec06e8673008201c4049824c8037061415e81de803300e425380ad014e121400a81cb15420b540c240119556130a005c00b06e22a92005c01b1ba235240088cbd08e60064253820f1a3e002c09e809f1d86029c5528a77142a1a8c1218eb1104e098c0568aa104121eac7308675153e311c15c853701ee00e4375813b045a071400a82c1090a09446f280a10096142419f8021002e0fbc1b9802f02b614940048ed11da6025c06580c1138616cc10e852f01ae02d2011caa1015a084c254803d00190086550812b094e024416a814b0469006e00c80ad00222a943518469020a2a7a00ccaa509862aaa008c827154a1a8c008896503090046552820f0d46004455587ab0cea28540568a0113de25a400c8535094e021404180870152029c0e58a69013a121403287fb019e143a00cca15154a1a8c50089ef093e077c50a8aa50d4627bc4b4820f0f5619d403c8a690e92022c01d401395562a9400984a707460d6a009c3711549003e71b81a3004a38fc00d4005801e2aac5548013094a083c0028aa1015a0d7455286991402084c035808f014e00d41618399060a0d2a009c2d1154900465098246801f209c5528957000a2a844fd8a130ab900360568a0313f205ba003c4890011001655284c315562a7c5528151000e2aa425280ad00720054143808f04120014095803508e214bc0ce81e7003a00a401e81a7016a07541ca400785a22a92002caa9011e12ac1ae804880070034146828f0726001400184d706ba004c019806700fa0e64187834a800b0e4c55484d7000a001c555400d801a135c001800f01a6000a007c0c9068d00360088aa1000608240a6800f055206b40a4810303660084555800d00be2a944fc89570222135c001824d048a006400083b7093e031403c805d14d2015c0374019800609341bf801d07320234021400f80222a840a6800300422aac26b800d049a09141048aa5140610f4509882712ae107c03c8a6900a602541ba809309720c3c182855909ba011401f81790fd2048403680dd04aa000402b400d805a37446a480391a16004465e847302120c4c09e8c4701ee06f41608251153e2a840a6826300be000c7308aa509ae00340078059006202fc0518381005637941278aab1d5e06fc2848aa91c4207dc1f68095068a0d241a38ec306fe0d941b58d1f076a008c21a81f909f20fbc0688545067e00641a6815b006e209c1d080a10556044a011caa1029a00f40518aab13f206fc5098103004601ec02e80c4808b01fc001403389ae000c25580630101004600184d700220934146828f01322aac01984d700060044126828f051a02645558013000e2aa2019c329000e2aa2008c05f154a135c008807907720e9c5558033008a0d9c073812e808b135c0088079074e2aac1db8003077200b40b08181155100ce26b801100f20e9c55583b700060ee41cc802d104a1f7c01984d7002210b403c4033868e0dac1cd4011860a00fc5528a9f14d2000c26b8405005a091402f805b001e00440ab80bf051e047c500836b008a0e9c0428a130046015c0308057153e06fc2958033008e06543f1806f00d2038a030c07b00d205aa02dc305007e135c01680ab003a000c26b8405048a2a7c5528a690a5e000402b87ad00c21624052805a80c32a941228a690a5e000402b8a9f0006135c202805f01be284c0b581df00c102ae0028181155501fe05e807e80d3259c0304023900205fc0118186808b000c26b8405005a0c141478011001e047c1b58157140202fc01f8a69048a025402f8aa5008a2094400817f008e00cc0df8166808b127c022403f80062aa41ae808f007d016e509816a80af2a7c3d680690b7a05f2022ca9f0f5a2aac074807b09be14ac03480b6805b000c55284d7015609f41b0805b153e09341a38245017e03e410b807900ae29a402980af005a14bc00e87ad00d212e41ba830d008a092c4ef811502d501165508209029a011421f814080bf2a7c02f8aa48027004c25584d70392020205bc153155501ce0398134809f334402740b583222a92054c4f105a1019e0338002814f0eb403983768007000c0564009869a029c09680a9001101366688039009902c666880391a1602ea054c07304b900160398004805b01cc016405780e6015a01bc073006d029e039811a813f01cc18c409b89ce2ab204cc07303f502560398288812301cc24d408d80e61102043c07305bd021603984fc810701cc1a1408180e612da03ec07306f101e6039810e80d701cc16b4005800a2ab2016c06b15422ab426b805b04fa0d841a3834f01f202fc10b8057096e086c1138aab0fd22aac1228a9f154a1eb44ab8a77059a29d4016406b955a01ac55180ab09ae016c13e8361087e01140a68209085e06d4220834f017e2aac1bf8375042e015c4ab87e913f203cc26e835702f501ae03c8aad154a1a8c26b827d06c20a0416c8a9f14d21ec429b8a1b01360d1c1a781b501f20914555806b042a01f44ab855880f32ab426b827d06c20edc1dc8399068d01de3d685890e9d01ce53c8aa480df2a7c3d680df050603fc295854680d32a7c2c1838f0e9d012602482c280cf02f40c74063801e004414780d480b7000c05e808480af2ab45548129073900c605f80308007135c001404f817606f4142810b07220f7403b404b84c637946e88e370a12))) (q (q (ReplayFast.packedGroup 3 0x22428d83bd09de311a00fca01000e0b445aa8a7514ee083c02a80e7015a209c24f801f014e129c2428a13030a084c0548a69153e01dc07f80db00a1007e55584c280372a8450189f90166007c03a401186e60342003c20f153e03f40058aa3015a004400384690035001e2618eb100220b440058aa30072129c04f8ec3015a1eb468f80a7104e352407e8d0b000a374400c8a13009e0b0400d8aa1002a001c297849f01ca0242003c023010602a400b8a69004239846f28d490016013409e8263064e001428483ef06e6034419f87ad01fa259c0ef89d709be0694291802f022e001a010c1971406003423b8047007a) (ReplayFast.packedGroup 2 0xb445aa820f1556001400c8de4800b347c00382d11a92002c0588aa30072342c00f810b037a0b0407080ad155611a46e8825100263b0c5508eb107d632f47308b55041e039c66880050a12006413180230106005c1f7801106e60cfc00480050246001a004c02f02b614940398009001e3b4476989c5081e)) (q (ReplayFast.packedGroup 1 0x1a8c0828a9e80030dc4002882d12ca00040058aa3007202b450984c30aba2aac500800d094e2a8401e8acb0256005400e802708e212a400d40058986) (ReplayFast.packedGroup 0 0x1362a9400080051546000a002c003154a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008800400a000008000002000000000000000088400000460000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008800400a000008000002000000000000000088400000460000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008800400a000008000002000000000000000088400000460000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 54, 58, 82, 87, 91, 157, 183, 205, 207, 218, 231, 235, 251] 0x80008800400a000008000002000000000000000088400000460000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
