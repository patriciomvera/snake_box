import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ba1742681d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x10c159) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e434839) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45582b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x63e)) (leaf 0x1822c4578a9)) (.fork (leaf 0xb215c2a849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644a889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1b434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14224446889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x106e06262))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45682d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(finish h)⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x2022043c841) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b43284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642b849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13623c45883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c718a7)) (.fork (leaf 0x10a17b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7)) (.fork (leaf 0x1c629451883) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1a432825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13625449883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2d857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da374668c5)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e2444788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc33857) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1131c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17a2ec5589b)) (.fork (leaf 0x10aa13) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea2d452895)) (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x10117b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea1a432825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2f45682d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b9)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc33837) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10d197) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b616c2981b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642a819) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xce19431823) (leaf 0x120890))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0xda19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe16c2b853)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xee1642b817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x10815d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x16a2cc51833)) (.fork (leaf 0xf61742d853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f18d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1622bc54831)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ae31c61847)) (.fork (leaf 0xee1bc33827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d638c6586b)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda1341680d)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xba16c2a84d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da39471865)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4c821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b434865) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19426845)) (.fork (leaf 0x1da2c45682d) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0x122894))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10e1ed)) (.fork (leaf 0x11018f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846f8dd)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfa1742a84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021f43d85d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x4e01c)) (.fork (leaf 0x1662ac51883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432825) (leaf 0x124898))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16626c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29817) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21842c857) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1021842e851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13623445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba1540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da39452865)) (.fork (leaf 0x104a07) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4768b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bd)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722dc5a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x18628c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ba1742a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x6604c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133836))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1ae1642b847) (leaf 0x20238440861))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1d432825) (leaf 0x12589a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc4b837)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x2022043f87d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac2682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x79072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ce394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe619431843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10e18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf21642b855) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc33837) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d638c658ab)) (.fork (leaf 0x19224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d452895)) (.fork (leaf 0xc21742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d2394718c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432845) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba15426845)) (.fork (leaf 0x1da2c45688d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf616c2984b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2d45683d)) (.fork (leaf 0xe61ac31843) (leaf 0x122814))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10d18f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15623c45883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xea1b432845) (leaf 0x124818))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xee15c29817) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043e841) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x1111a5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xee1d439833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c457891)) (.fork (leaf 0xc21642b819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc33837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842e859) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1da39462865)) (.fork (leaf 0x102a03) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844f821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a22c448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b44682d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bb)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10e1c5)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x114197) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16e2d459833)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2444688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3646b857)) (.fork (leaf 0x10716f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3d86f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1b432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2fc578a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10e195) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x16e29c4b837)) (.fork (leaf 0x10915d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f861) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61742d853) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1be17c2781f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea2f45a895)) (.fork (leaf 0xfa1742d855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xea1a432845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x114a27)) (.fork (leaf 0x16228448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39833) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33857) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1aa33462845)) (.fork (leaf 0xde1a433827) (leaf 0x12689c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc35867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea1b432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1121ed)) (.fork (leaf 0x11318f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16e2d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xce19431843) (leaf 0x120810))) (.fork (.fork (leaf 0x10613f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba1542681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43a85d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d436865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a626c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043c861) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a433829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be27c4781f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61d439863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e22c457831)) (.fork (leaf 0xf21642b849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842c851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10817b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x85)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4748d1)) (.fork (leaf 0x12e25449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc558a7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bf)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21642b855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22644b889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc53827) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61b43584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xca18c22825) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b45282d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762d459893)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021e434859) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c658c3)) (.fork (leaf 0xd219c32849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4781f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c631461883)) (.fork (leaf 0xea19422825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x16a25449815) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1b23542c855)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142428880b70a7e0b1a28fcb431115146e16788430efa1dda282c1770a59140e5c188430a032c7458344ff82c613e227ec2cf0efa1eec3bb44fb85062f6c13e44f9884a108416344f7962e2b445af44f597062c5459784e489cf2c7459083f089cb2c2c5c144db94b2296c16244af896a17fa256ca29145a2e3a254c9db095112ae50e8a17171d12a64ef82c8894f188c3128890892b1c0c5ba8105091704bc09882c689130f041df82c0890f0ec41d682c0890b2dd423b8483810e03f2240c3b507660b0223cc387071a0b1a23ad01120410d461a88e7488e70d44739446f86a239c222cc3511cdd114e1a88e6c8237046c6c5445182363622226c11b1b0d111608d8d848883046c6c1430d861a35f221fc30d1af510d61868d7888670c346bb4431861a35d2187c30f1abd10b61878d5c88570c3c6ad440d861e3562201c30f1aad10061a48cfc87fb0d2467d43fb869233e21f0c34919ed0f661118cda864b0c9466543c3864a3322194c32919790d2e1948cba862332b41a58311193d0e861a58c9a86df2dbc382405796e2015a1b6c0a506cf127409043658e6223121adc3bb05810d665bf85a306af0c0c1bc4355859a1bf44c086fa86a73a1c7448305860a2dfa1a8ce69000239aa1a7c8991136227444f82c912d625bc5c74347824200e4093431980a62dfa18bc08701010c4e52e8a5f05890c3e6a982cf1aa90c366b8879f1ae50c2e6b08bc51ac50c266c681a71b1d046e6bf82df1b01042e0858d288017002c69c8d290612002c18a83491a72046c6768cfd1a1e002c69d8d171a410c266808bbd1a05046e6948ce317663392005c34f02360d2467f831519e20d1c670832519a20c34185830f06260c5c184800b203e4074630400b801631ba184c30918f90c5e18b8c8686270c4c64a430f861e3292185c30b19690c3618c8cc282370d2418a8223064a0ca46898d151a02340c67e8ced19de338c66e8ccb197a046c188830d193a327c64c8c8d044a322a08dccad194e046a1a7cd171a490d2e1a58c890596322a1a5c30d19190d2667982d119e90c56111834719bd088e1a4834b062a0c441868caf196232a464e8c9f193232341118c8a86970ca465f4349864a33321a3c34706520c646604347864a333a194ccb7000632e2192ccc5059a331a18cc30b062a32ca185c30f0616328a187c313061e324a189c3170626321218bc3170632407480d8c5e8633002c6364317861231ea18ac30b06223282185c30f06163242187c313061e320a189c313062a406c80c8c5c862b002c6354313861231e2188c30b061a323a185c30f06163202187c30f0622406480b8c5a8623002c634430f861231da186c30b18fe0c3418790152026315a187c00b18c90c361848c7286170c2c1869017202a3162186c00b18cd0c2e63a830996e231c2005cb6d18c500260048c1500150c1e0048c1300150bbe0048c1100150bb60048c0f00150ba60048c030015001e0048be1001500160028b9f000d0b7e0028b9d000d0b460028b9b000d000e0028b99000d00060008b9700050b3e0008b9500050b360008b9300050b2e0008b9100050b265b98b6f17150b1e5b88b6d17110b165b78b73170d0b065b68b7117090afe5b1800a857b2ba400542bb9472002a15bca3500150ad64978006856324ac00342a59206000a14ec90100050a5e3d1800684e71dd4001426f8ee2000a133c76f0005097e3b6800284b71c8400342558dee000a129c6f500050936378800284971bac00342478dca001a120c6df000d08fe36e8006847b1ad4001423b8d66000a11cc6b10005089e3578002844b1ab400142238d56000a109c0070d520012101c0070d4e00120fbc0070d4a00120f8c0070d4200120f7c0070d3e00120eac0030d3a00020e8c0030d3600020e6c0030d3200020e2c0030d2e00020dfc0030d2a00020ddc0030d2600020d9c0090d1e002a0c8c0090d16002a0c7c0090d12002a0c6c0090d0e002a0c5c0090d0a002a0c4c0090d06002a0c3c67f0011061633d8008830719cc00441818c8200220bfc63f001105f631e800882f718ec00441798c7200220b4c637001105662e2800882af170400441558b7e00220a9c4af001105462558008829f0c64002414d862e00120a5c31500090516189800482730c3c002411d861a001208bc30b000903e6184800481eb0c1c00240ef85a20002076c2cb000103a6163800081cf0b1400040c385820022060c2bf001102fe15d8008817b064400240bb831e001205cc18d000902de0c58004816b062400240b3830e0012058c185000902be0c18004815b060400240ab82fe0012054c159000102460ab8000811f0554000408d82a60002042c151000101fe061800480fb0304002407b817e001203cc0bd000901de05d800480eb02e40024073816e0012037c0b5000901b6059800480d701e4000406980ea0002033c07300010196037800480c701b4002406180d6001202fc06900090176033800480a30194002404180c6001201fc061000900e602f800480530174002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3123b9c5fb170517ce2f98b828ee317f45c1476f90e22de23b6c86f16f1001e00388fc8ed70004482476985de2d5a33cc3070cf104060808b748ecf22fc5bd476591762dea169c00105a51c5e0538b730e2d0ba61748a3c8ec70b3c0ad44b185d212c23b0c2cd010103ee07d8b74820b04145ba40fd81fa2dd207fc0ff16e9040e0818b748ebf0b2c015431b800a0c6a3aec2df03251d6e17685c680e3000c0384759859e1dda161c00705850dee1bd8b7e8eaf0c1c5af438387062dfa1bcc37916fd1d565858b828ea700245b34751960a2e0a3a6c8c116f51d1e4368b788e8b2c345c1474396122e0a39fcb07170517d62fa8b8284ff09fc5bd428185022dea27dc4fb16f51bee16686fa8e7b22f45bd473b91722dea340c0090d011cce2a28549171910ae5c1885710ba2c1a1fdc89b0b250ca621583291a8e34fc69e8b75026d0ca61fd8b751a2e346c1948d01019e340a393c2a305091c965bd88bb186a22fa391c32f066a0b02390c62f02ee0d2238fc0e301be0b0238eca09188a283a38dc2af0096048238acdbf103e3702260c4c105811c1600486590d011c0e56f87019562311c55446cf8d9e32aa2e1c5c31fc91bfe2e18fe287f70fec69946b38d66335a355c6ab19cd1be67df85b31f811bde2d6859b17190e3e76d838f1db91bd670888a11c251bce79589e11e59128e15684a30ea2048a378c9430662282a377c82d04420b2400282c68ddb393c1568e4c8dd7387c7088bdd1c251ba65ba80fd176e03ea373c8e311711b9639888b88dc70c0c29b46e1962e2c545c746df8dfe2dd423480fc8dbb2e0c2cf8b8f162a2c2236dc9dd13b22e3a36cc7130a3d1b5e2d4819b0ae91b5635e895a8da71eec3e182c4855b239c5bd82ac8da32dec145863c84f72dec145827b0d7308d411982c087fb1e74404437f86fe2dfa1ecc7d30faa0b121a4c5b10d390c5616586b8861f1f3c3e382c4861b2de443a8c2710e102a605480ef05810c2e4c0897d0589088e0928bb10255046e55f8a4d0d41042e211841f1719042676d839f1db903ae5068c491411002e18586d102360c341928d6f061e0ff41ec800b04460c541a48d4f1a7a35446808d170212340469e8cd301d62dd2084ccdb19de042c6808d3d19c60422085ccfd19d633ec6888d21021634d21ecc3d91a16345c68f43fd9a2e0ff46908d3700163542368c3091b310c2e6d58da90da20c2c6cd46d1864a35ac21f8451085b0c246cb4325885a1b441fd8d37064a0ff469146d19a9a0fec6988d291a9634fc5e08d3c87f70c9468b8d1e86530c44683432586220f64686431187f61b44369832506521b3c18846d38d663362368c6ab19d11b3e653805519511b2e72d80071cb91b1674a80051d2d1b0e75189431d491b067ac849f1eb51ade7da8ac91f6d1ad6800830720051006804800920150ff61ec8d1108021aac18a8cec87b30ff435a86b307b11ad63558cea8d67334c66a808b16e90c266c6830916f61f5c6c746b196f22c6c3c3886c8d5f1e7446f889284cf2e0c13386ad8abe2c12355cce3014e33922b0c79d11be1582354cb83163620e458546a785fa0cbc16946a596f21e1c5bc8b1b11a621ca351c87316f10a5e406829704960b2214bc809052e20321adc3b706b51a865558c37156517e62fc8b828d3f2e0c59f8a531609045e2088117082d1a76181852c8d37292452582c48d332dfc24e8697809a0de20d3c1a70f822dea34ac8cd16ea00ec07f46938afe12fc2844691896e142c347c53f0a820b1a26ac0d101aa0b02269c4d509a60b02346cb7f093e0e0a345c96912e60b2205ec0af017a14ca344c27b050a2f7c46246878c0e12f42ff468593d227bc16444bb89762aa2341cabf126e2aaa33fc1630b0919f62a081630a1919ee2a081630a1d19de5bd82a7032e13ea33ac30316fd19ce5ba8035020a03fc5d6467185f614fc336c537178e14c22e5c3a70b95015602a8b7e8cd702b4163455f932a157a334cb7b0f72214c45d402d805a2dd2332c9350589195e4c989351415192e5bd88e1109a22fa321c93714ba2aaa320ca5714aa0b121bec37d16fd18fe6e28dda854b12d415245ab91d61c3442885aa8b3f2ccc2cf463d84f62dea31dc2a7025518e67e482ed1f9518de5eb827a8c6b12f42fe44279e56109c7964633855e04aa316c8eb11de0492312cbaf0249186e77f8f148c2b3d941748f668bb73fac2ed4609854e04922f2c4c70be5178e5fb85fa8bbf2dfc2d4837c8b8317047fa45db8b823fca24fc49f16fd175e3d887990a35174e59c8b2f171d0a9630385fc84df0a941374237846e2de444d88948b9f2ce44748b668b97181c2fb45a79696169a2e4c3f517ce0fda2e2cf9b0a863e722e1cfdf0c1e3f822e0cfef05de3fc22dfc85510a60b122d7c4db160916ae5a085a78f3a222a2d0c939141916564c885948b3f2cf45c7426790a2213c16242458f3e09142a7425f84ce097c44a45978f6e2ad22cac98f0589164e44a8c41111916464048c2f101509be13782c48b132cc459d8b8e8b0b14345f3850e8ae32dec3df88c084fb09f45bd427984f22dea2b5c53317da14d22b0c84d1682222a2afc9930589156e5bf838117d60df22acc93915590e061c08b7e8aaf0bbc321428396f60a9c141454f909a147a2a6c28316f514ae2fb8b828a530c8c18e82c08a4f) (ReplayFast.packedGroup 6 0x2afc48a824792b6091c4b149178afe1b5a489c70f0df516662cc8574921f1f4436842378f2208da12dc74704b61a8a06bc0d301ae0b02484c2c511e60c52482c6210c621d423cac7951125240e29684110f3e029c2c9490195722aca47fc8c911fb1ecc46248bf8c0e22fa0f2c1df1786079247dc2e508420fe247cc7cd034a1cea47bc73b18621d9a479c7c90f8a0b12477c493019a11823dec7bd0f720b12474c6bd0629239e25c84b70581134653084d1170523060b987628f0b1e143b6436f91820dba472c90d0ed5235e46487bf1189234e44a8c2d1121234630786070e85230e58d873e9183022c5ba48bf8c1e1cfa260c4bf0981222644488810112172245ec2d905a522ee01780d703321d7a45cc30105a50a961528b829167058c0f148af91c22312454cb830c4e17cc452c231045e0b02451c2dd05a52226104820d09f1221e0cb819d0e75221614582950ecd05c60b887629107133c26682c083b7076c5e581dc9103082410682c690f7181c2ff487985420a2c0cb828490ef00c40da875e90eb1ca437d4873949e2944162487192822822437cf35084d21b65bd87b311921d32435cb7b0f921cdc39d44f78a7a185c29b430794420c1c46884f690d32dd40828bad01fd218e31781750a59215e163868f02d614ca42ac089020111be7ba8f5108dd1f7e7978f3e88a7114c79047dd9e123c823ebcf091e351f0e7708ef686a70d4c76547c19d6e3b2a361ceb71da10f861f086c28d971b2c36147bb9c2e38b23d7ce171c6518e631c8e008f5b37b470047ab9bda381a220c4411bb50c261848db68e0f367c6db46ef861236c2376cd9f1b611b1622987df1e39114e22987dd1e15114e21a87d71df110d621a86ed1dc510d61a986c51d990d4e1a983e1086a114c73f435386a63ae21f0c6b707c21f0c72246b78d6e1f0471746b78d6a1eec70c46b58c721ebc70146398c721eb46f7463988821eac6ee4441886211046e34431861210c46d94317859a004c24083168613100c1848da08057003c00682cb009a14a40154081859a0344043822b010116f641282190ddd091605382ad048916ee4688307144a2b445948b5e85732d64383405b8572016a1d0c5bd0b7501662de805886230c4469683a10d6e3512201c31108061ad469745c38c72170a3f0c7e10b851f9e31c87e690a71f843f348459f2e3e9a418cf991f4920ae7cb8fa4904f3dec7c548239ef63e22410cf490d55207e7948f3a903b3ca479c481b9e4e3ce240bceff1e2d205676b8eec901f3b64776480d9db23bba405c4591d850d4671c83508ff738ec1a847f99c1e388a3face0d1c451fce7078e248fe3378c6fc47ed9bca37ea005c00b1ba51fae0058dd086231fac1888d088fd7341468e44019ff21002228cff7080110fe7fc8ffc885b3fdc7fe4325864a36ea1e1c3251b71002e192800b1b790ca61e18da2864b1fac2168451087e0ca41928d6c8fd70f0c6d347e987863692200cffb080117067f685c08b873f742e147e79fb6170a37fcfd90dfd1f8e7eb86fe8c733ecc31c47e19f6218e2367cfaf0d9d1b067d686ce8d673eac35946ab9eae1aaa239cf5508e518567a986150d823d7a30ac6151ed51f7e78387dd9dea1f5e76f86ed9d921b161a98eb488b33a1422c444d9d061132222ce8108891b0e73e843486a7114c36186c51cf60d4c74546c58d8a3a62361c6c31d4d0d46725835088673924219440d9c8e1032365ce4307c1114e3e184530d9639043768e508d971b2c72f47c39c561f0670a87bb9bfe1ebe6f587ad9bb21eae6e184419b5e10c61848d9c8807350c1d043098d6e0c2422084311aca350420143098612364235bcd2b0d6b341468c434b99320d2a23acc970695100623a84010d6a401a200c401201d11d623a86b70d6a401235bc401201918e631c8fc70d6e3ef231cc6391fa11b3e3678fc50d6e3eea367c6391f9d1ace3598fc30d6e3ee2359c6391f991aae35586c11ec51aae30a8f6e88e711cc3608f6088e718547b6446f88de1b047ae446f8c2a3da222cc45908de0d4c749446f8d8a3a8222cc6c31d5d1136226845906a63a4222cc6c51d3d11363618eac888b111422683531d1d11363628e9c888b1b0c7554435886a11141a98e8c888b1b1474d44358d863aa21a8c351086a1bb472c44358d96399a219c47308661bb472b44338d963992206c46f081a1bb472a440d8d96398a1f0c45907c21bb472943e18d9639821e1c3c3089a0ca46b4843487870c246ca43a187421114219840d1acd0e861848d9286970f8435586b307860d2c1d086ce8f5300f45ba47a794a21e0442187588f4b2dec0d286d08f472dec47186e48f432c6c59082e70a211e4e31086e28f1f2ac42d98b7e8d4f0004353415b859e12e40b0815a8f1b0b34063809f010118d63728b7a8bfb2e0c30386348b972e0c1d386070b962f6c2fe478b8b962e0a33acadf15c619d429b467f8a8219fa3c4c2cd010e0ea4040400980122d9a2e7c0090b9d08de11682368b8f2e0c58d8a4f160d15162cd82ed0a8a0e4c2e34783882e2fb420c43558e6a20fc1aa477b80de01f420a477988362ec420a47779416308c50945fb96f221d460d8872829b04e40a6850c83270b7c2a0816d0412058c0c945f7970617ec5fe85f68eeb2e0c2fe8bdb0bed189631281288baf296c2eb40c585a2))) (q (q (ReplayFast.packedGroup 6 0x2d8e5b18b7a96d32d8c5bd46b18d622de2436cb7b11be21b25b3c8df10d52d960988b7496c7237c4364b6196ea233401a80fe96bf05940f04b5d919223340ef46b190821ac25adc16b03421d8a5acc12500de04825abc7370abd2d5609386250132011c34742b592c6091c15a4b53922a2afc4b18919056b0ad41644b518e56244a2a4c48b0a922cba5a7cb410ea12d36097809b024d01de07e807701fd16662bb859884430e8c06c849114a108666df8dc1043208841634b45893a0294208411383ba02cc0ef410d822604343c14b398f3e1e742984b2f826604d45c64b2d874a0c0445e4aaf829e0b1a551c8e311fd2a860518788953b197c39f49a39f1a20ac42985c11f263e8436087e30bb62a724b7c1a303b916be5c18b410b5d100e2018a568ddf0fbc5fa83f08887288c24f8443142511067d086c10fc50d2e5518dad16ea0d2c68b86ef0c7e2a1c22046f98df2268c557896e92d71be44b547e18df21f82410c9a3104111be55789a308dd1ace37c86b28c2b268c30a47e995461fa2365c9a50d9511164d28444889b2694226480b934a202a1e1caa307850ca6551832886132a845518308864b2a8c19243e19542269455183e086a72a8455189a506a518e65518aa10c711ad65518aa10d691b1655089a515461b1221acaa11546269421a8ef6964b2a8455186ee8d6f2a8c55086b696432a8c550844088632a8c550843088072a8c550840286232a8c55083108fe3002c3f847ed80161fb2229caa3134a2a8422948538df2214a2e1c6f90b851f9e37c87e68d9f1be436746c18df21b02413caaf104d208e557882288e7268c23946ab93463d2c3554b1f955e3dda589caaf1ef12c460ba87628acb15945648aac961b1cac4ca8a0880bb077402e81e2961706ac0d782c08dcf1b9c5bd41b7836e06e41604b09893a049c09280a1009a0b02583c28b034a0772582c8e30f962312581c1031742040257ec985130e0b1257ac0cd024d2bce1d184f90b9115c6426857095df2e0c4268b430ea12bb6426890495d72dec0cf86d095d32d043ce889293d711a42e4438b9e0a109c4f5427f96f60a8c065827e87130e241c58b8c95cf24ec572ca1b14152b8e7638b7f1dd23bac56bc38f1d9e3ac475d4ad59dca3b9c1c78eb10f812b4e2e087e30bb62a72568c88d1872222a562c6610e752af6470884b08e920ee41d8b788da72b1c3694abb89220e8c2084ab7957e2aca3f5c8c916f1002e55187eb001608446d6400b8786002a557cf7109a23dca551cd6102ca358a37cc6f916fd2a861a58b7493472dd44d14a9d9ffe100254cc72b0e1a1bea54ac06f00da0402549c0cb034628f2548cb831682294c2724a8f834a2a362d1857495171cbc36688e895132dd406a828b005e03f2543c7151b352a161818a818b4614b253fc1a3146d010e1ea83cd01f900b6021802d0ebd29ee5c18621054916d62da85a5155929de238847b171922ce10488b294db288c23487768cef2dec065867694d7277447d82c694d32d045298b0e94cf0b141878a6094c7127c517841a94c31cbc366831494b70bec2108778923f241c48f876a94af34fc09b8d3c94a311a42304225849a089416240db81b603645054a4d8606124420d4a458e561cbc1624a43858a19043cd84fc947b013451b4a3b948e2c3a51ccb83131628d251bc02f0ebd28d65c18b430e85289e5a18631083524a63848928944b16942ba478596f2226c3c24597958e165a50fc2dd14390ac64ae82b112b5287617f82d2942f1a3c2b54a11812e020a500c6130c0217fa4fecb7b0516069413e49fb81760b1a4b7cf131e4625ba4cfc99f12c527de1ca82c6812b025404149f58aee2e324f9c5c51f4127c60b685410ad514e64ac86170a71155e4ac860b0aad27be306867893db256433649eb9e1a279e78f8f3088eb1c3444543119a2e0c421a5c475007a0d2a4f2cebb1d9d278e0cb89da93c3040407e877b00a20b1a4eec089084a1722108cdbf0422370221bcf2b086e3cb24edc2c7110200d40f249d98a622fac29a49d79f023e3a4e4c42d08a1271e6df882d1b81271631886210e85270e6f48df0938300bc0f249b794ba26da342cf2b0d0a3cb24dfc03d03c926f65638aaa93730c0429643fb8f220fea4dbc90b0ed526d614d82ab12b126c630b853d0a6126be199832d058126b6114822b058126ae14d827c80d301a416049a996f60a2c0cb827c934f36fc4128dc092d73e342e2882b1f263e844b549a59cee0bac73c49a39e9a11f47a749598a7a25624d0c28f05122e32408c48b01fd08fe3ce8adf07fa08fc408496f903e21bc4108f45104611cc4b7498f9132263a4cfcc1712c1267605389908f2b226c3ca499b811603f24ccc7590589265e180866c93230a9c090498f913e2e3a125cf231e69090612582411025020e041876092e73cd47a248bb809e22ea0abc15717191b4e3698aaa92df20ac7bc896b1f0a3e4c7d0443b88760b1a4b5c8530d8217043f1842d0bb6114233bc67716f5257e570875292b314ec5c64677851619da11bc22d1236307c11b494f913a0b224a5c2a91719251e199832d0d7125163d887b5058924ce6f88e0492632b1c4ae492f92ba310c4af492d8dfa1bea495c8850dbd24a644e8890924f2274385889084f32dec13c8bcd04fd1aee35d831492371e4444d88929233) (ReplayFast.packedGroup 6 0x18547978f42889b11344d284591d89304e2268ec0963f113475f46158c2a2c7a239cf4708e516ce2d98b7e852b0a545ba4bf98d3630525efc015182507160e281bb12822eba2cbcadf14a6165a50fcb8310762d3a492c723058213044924237907608da1d6c32d075a287a5adc97917f10026570800891ef0a9c47b4a8b82ba2d6a3dac7b5151515c62b88b7a947b032451e49b795be2dfc18185b30a59243e49b89b690ef1f2c487483f907e1bf443a432b865621da451c4b70602228a18bc00d062d290e0ea8a42965b012c5ef4aff899a2bfa193c32709922cb25a8c98d16a1293e4c98a4e897f12fc1d282dd0d4d0a76265829c94ff035453f47b9907a1df43dc87588e0f1fa43834c5987461244181841890ab21545ba4c578132049a623c3a31499310e00f801909f12fb641b8bec98730ab41518ad0986f250449f82c4986b2cfc3a24c3182522eec0914c2f963a1d0a616cb430e8530ae26484cb058130a6420873e984f0b4c1604c259706197c2fa4c23922a2cac4d94c1d9e8a11ca281cb8314be140a60cc1af182f013c3af4c15858a0c3c3cb88350f01304e4418a1c98232e0c4bc8b1d181f20e451a4c098f2e1e025fdc97917f5300e4738a1f0581300606c81068f031e043ac4921924208fc1644bfb86262fe658e883917452fde26184c505812fb637e8b1097d3125c2304a43839a06fc41a8a428f531ea44ad40cf819e2dd25d3c127174e04a25f1c82110452f865bd88df12821f2c5e24bdf8192066451b4bcf87320e745c64b2188622c8431f82111b5904ae0938ba902552f3658f8f410c292f16424873a8de3286c378460980a61822424c84b10920b124b9c73d187e1d923efcf2312e611ca1cecedb073a3b721cccedd1db60e645bf439d873a2dfa237c7df08dd2f0624e805302512efe5bd87b311be1d32332c93b0cc91dce5c185f517f61dca5dec7370e6a19025dcc8911852223a5dbc54102de27625d9c2a3024d2ec60cf81a305812c0e5818b74975f2b7c1878aa8828725640a181490d1d2eb60a582c6975737f437a8b9f9c0a386a5cec5a50a662fb4060440396ea345c20144419f2611025cbc72306be01ac3c14b8b96b222025c4c035041a079a004c8f500112df6296811d0a692db64c4898d05892c464c687110df52bfe1d98af785b20c7450e4733826604d4399848a93eb1cc456646eb8af627d2158ce210dd637f4702424192ba0ac412082c895cf286c4bf8ae70cae0b12572c3a70c4e1a1a566c98b145e1c721becb7f06fe2fa41be492585fa0e94451492392fe2b9248ec4c91171233616084d50ebd037606e886c91830a2c0ef40fb80be018c07d486d81421d823abc0c701920b0239ccb131f09194618187788a9f02945b741a191962b343ab40c18b4a14d2042cb750bd617b42f485d50cbe1974328864516f621b4042816116022bec57f854f03421d8c060872516f215fc466805d03c602b4163848d14362a9450545498e6e1cd4162448d85ca2e6a060c1a10ec61e7c2bf87390e621cdc39a88730cf6143c58888df0d1e14ec2a48b7915a200d402e80a703c2030401f8959091a04a22a7cb010cbe2d8c5bc43f582422edc091429d835a23020a2ca2314360fd2047cb7b0e6e2e22042c86d0bc217ac5bf808f053a17ac2f0886d0cbe2dec1678af716ae1cdc39a82c50bd217545c58b7f0bda021449f876a811f0c0c3bc4085972e248c48e89250f3e02140478b7d16862c442d188df16da153c42681450e16224c16380030592226c5bc429d8bd6178432e886d0cbe2dec1678af716ae1cdc39a82c50bd217545c58b7f16ea17b45cd8b9d173e2eac14e8b970f3e023c58888df0a9e27345098a1a975717ac2ea865f16f621b41678af716ae1cdc39a82c517161dac49a4ba5909a2e8e5a18b0e973f2dfc1818778973b0b3c1628b7f010a2e5c49f876a972f2e542d18b72972b0c143bc4b8b8e6e0b3c39a82c516ea0bac5cd890a95ef2bdc5ba4b6f882e2fa420a4af782c22e745cb8af7059e2e542af886d0cbe2dec2f485e10bda17ac5c5865f16de2de25c5c1a10ec62de44208b0f1686106c07a8725171615fc0f1805d0cd52e765cb8af70cba2e54436865f0baa17842f58b9b059e157c5bd8a1b0cae16fc1628b0f1686105c053835516f12e6e1fc8bad07e52e5e24f865d059e2e542af871c95ef21b432f85d50bd217b42f58af7172e2c745bc4b9985ca0b1a5cbcb99175a0fcc5bc8b1b05ca2dbc5cb4b9987f22de458d82e516de2e5e5bd81a10afe05842c2876301620b1c02e8b8b0e492e5632f8b7b16f221045b34b89838a06ec5c48b7a8bbf014c2ef4b939446282a5c8c0470c492e2e4668b788117022c5ba4b858b062e125b3cb6716f52e2646487bd0ec92e1e4268b41161d2e1601d81dc970305cc2964561814e02942b045178ec6145c2874b7d82d61d8c05b853096ef248c3b5486d8afe197c32286510bd217b44364a4f949e2dda5b9c92316e52dde49a88e482072dd401b847702052dce492852c96df2dec42088c90e49087e10d821f02152da649c859690db2dec5b9886d10822de2436cb79010a023c5ba8b6910da2e8414881e1021602b410f84f896d32da45b74b73834205843b14b718052088a5b7c08f010a01740f180ad09f123de5bd82ad109a23da5b6c923124a14da5b5c9350ed5)) (q (ReplayFast.packedGroup 6 0x28a44e6898f111d0a1e5bd8287135533e62e085db13911a9e24486a68fc71f8c2ed4b218c02180c5c649a580aa015a201ccf90805268e68d8cf91641266669189a2869733e468d834a8df3348c37c496b9a4625aa3e1c9990f85205e4cc88168c37266430d430999f20c221f0cd1b19f20f821a9ccf91a360d4a31cccf91a3618e235accf91a361ad2362c9991a3633e44d286c4964b33e459246b799f2346c35b443199f210c2188ccf9062118fe68d863e8fe3346c3f8400b9a36002c6f18dfa88a7266468d8cf9134a114a2e0cd230b81176e69185da9a97266477d4d499a36378264fcd1b1bbd1d1e4cc8efc861b0c343a34bd9970618043098770929f144428987708edf2e0c3b88bd90be900ce44d894e805700cc015476382c21d8a3a3c76f0bf6183c64f417b82ca1d1a0abc50d02ae14240bd850c886b346c4cc8cf91d8e10d2569cd230fce2b4a6a3ce1d1bd21eb26a2c3a71909350e01483849a8316cc2d28aa88d8f294c38146bb8d8e1aea3d7c7af081934ee02a88089a6700ec6994d3995922aaa69bcb83163630a269ac49f145e104a699c1610b1e07721fbc3ab12fe0fda698cabf148e2aaa697c8e11066235a696c07d00c62eb2695c49b0d0105760b5815d0ec5349e5c1897f185d3496310884d1705348e7f386311fd11fb668d8de10fd9348670582b095071e7c3188a8313b1177e2ef8b7e9a3f2e0c52987549a3b181c5c1860f117e31543a1417182c205c268dcdd51076375a68ccb830772189c67849699db625a476e4cf1970633c42f94d1580c20b1a66ecf8f1e623372689c7391f2534465c184bd1a1f2e0c313878a9a1b1f2c3814d0788ee341a685c7bb0d95342605183a90101341e01b835c976b10645da841a9a0b2dd404484771605340e15181a50516032c32f828492bf28c44af4d0199f234a452b843099fb2dfc24e805319f933fe1628b6d0ed533f65bf85a906420de267dc40319f334040678d02994b37cc7028ca499ef2c7c7694b6b93122daa67ac72d05811c6649b893d05890ae615c871899e70b04051841099e3301c2fc47b592761ed25c0c88306062e024b7c02f12dd33be58e88391389258601e803b12c133b616382e50a4d33ae5ba81311971339e0318cb897332e6427c8ce7058d2d16181862f168933a6212809b0f05339e347831a99cb2dec420872499c702945fa4ce1881a386c7184cd79966335a31ec5f10bd618f266fc3a5058133765e68f8097eb2fd42084cdb8cfe33525facbf5082533665bd82a3051613ec2a68b791076140266bc68f16711d163a2875099ab13e452d841719a7026c1634cd182c615042834ccf82c21422666c9b516b101ee1f8807b07f1332e0ba815a881b269420646cb934a1b2a219c9a508651fee4d287fa86a326941a84353934a0d4a21ac9a50869332630384b50a2123364d788cc998f2d0c41c8750998b0c0c5bf481196ea044c4084745987a1d12661c2c102c232fa660c62f013a105265fc8e70d1e161265ec08b0df6211c5bc42f385e60b4a3afc0ad0156078a071c0e300961d7a65dc3030f2602c429646058c0a19e265ccb75006a21a265bc7970f4d32d624f8a6319662eb25d1c98b174532ce20d80750821119631086310ea9118623283a308c132c62af82cf124932be76a8ae28a032e0c4bf8500995b014c4c84cab9706262c3a84b0780762c1a3c0ca4b0f01270e70f82b10dea270a654c0530445329e58d8b7894cb2b2453284d10a11329670e8de70f59328e4198b628a3314647c64ca1948a2b32084cedb1dba04244fb4c9f82ca1422551c84115452a0654085a318bf02c429b42e98db60ba205bc0b70a211f365bd884d0f991dfe3668c5e84e71e7c54041bf837e07343d8877f0f2e09ca64ec0990255321e4a08c86993724e450d877699331e7c27e4c97852a1d3264acab915b62ad2649c843108e0b12345cedb0d163b72648cb7f0b62014c1bc4c8f8f361d62646c9391245322e56489391555322639a83d894d320e45344c878e5e3172282c5b10a0932161d587509907183c303875499030294249841097bb2e0c5238bdc98ff068c0154b35966a227c44749a59c7e0a5471e4325934a0c945ea8db4864b0c946e64bd59b7e37045ea8dac93333bcc77883aa84e721cc4cc425384a609cc1624c7d8c1e17343aa4b9388d22e4a63dc46118f311b42318b8c8f9b2dec46f87cd0e75120e5ba82c101ae120a17ac2f505a51416311850498ef24ec35d4c75927228fc56f8abf156906a60d48a3c98e72dd423b803b0dd11cb63ab83168e531ca439682c498e3083c1058b8c98672acc6198aa898df0d242d8830318db30142974c6b8d722fdc3b14c699b361c1c6e48dcb042236b43764c6796f60364145863796f618dc13e4b47968e1d4a632cb4110722c6c51d4c63968220e43ca894f11253186187880898bf23ac1fe46cf9f3e1b3a5eec97f17b931764c58a2f14112eee24f8a2f09f21e0a140cb7b0c7a2eec1404bdd96322c4a3fcc8e10e751fce3fc87f31c22384c7048bdd1bf9316e5fb86070ee930561d583a30e3909fe116827e96272e0c39f8c410e8925c6394872d0625209e06c80cf0ec9208e76d8edd12e11a2634487649043208441346ab8d56209a222c6ab10451036206844487870f0c6e649a5864a373a413cb13104d18565898f8688b3) (ReplayFast.packedGroup 6 0x3e347e985b316fe3b1c2d88ed3101a2b8c3a38817085e0e8c5bf8b831fa637f437a8d1b1f1a100c6348c9f1be22eac718840d1efa17146cd8329064a35246fa8e091c3e38d42198c131d8e3b4c57187470fda1fcc1a8844d101a205c2178491060620e42808a5d16ea33bc78c8cb30d0a3ac41a98d9911d6370c3668c6119ae33aa217cb751f523cf464d8d7d1a52352c52b882d06963612214c28b032e19c44ed421d9b7e370410c821d085210bc37b43539b360ca419287ed1a9237d43f983511c12387c71a8433089a304c7638ed3101a2b8c3a388171b5a2dfc68b8b751f5234a452b834b0f5a1eec365882d0f82352c7898f23103e21bc22289990e7211cc6b887c306a60e5410c46858b1e11ac01d831f0cfa174623c835c8a9f0c0c6ba452381c22e0c5bc8b1d1072134439f40e181c2148c5bf43db8c42106c65985dd16ea0a2c21083e519d60f6c54489e117be1ae433e8bc30d21148e1dc8621149a2dec33083b90c4212d45ba8523128e0882291c5ff07c50546590851081c32dec070822d16f216cc5bf8151054609e40658b7482a30c0c49c8a1b0c4212d42a78dcf0eee284c067849f014a0a8c5a2841317660d1c2e8807d0d1e144209fcd3f027e34f2070cbff0b8a3df449c8a1b1b360ca419287ed1a92379c6fa87f31c520d445bc86f51bfa382470f8e350866113479e85231f1a3c647d48b7f1d8e16c46d68b751a2e100c6348c9f1be22eac718840d18263b4c4068ae30e8e205c0708b7b16ea0a2c5bf85ad0b6212d479e86211c5219243bb8a1301b634a424f8a5706961eb43dd86cb105a352c3128fd50baa17ac28886510a8214543998047006a03fc0a8812481c3038449c8a1b0eed03866948a5701c20d2c75887ad0f761b2c4168d950f82352c4d389c71e261a14791881b10de2f8c60e882b0e723e4c7d086c10b8617044e485db0dfe1acc7cf8f8f1f022f346b887c312d20e54412415182a226d25ffc5b316f2153c5bf4bdf9272291c55b454f957e24e42ac8ab70f9e153c34d40e18606188407087f9893a36ba312cf7d0b8a35f2288c5111786142a2a7c6fd1436188461183a717fe1942070cb7b019600ec63f8bdf04662baa015c0e10055148e5bc862116f635b429185ca82af0f640ab43758b1a180c1ba446d854e0a121bac46d052619e20bfc2630e75055e41987f882ab04cc09a8ddd0915045e2488627077203340528c810a9e045c1ba8625026604d4245816302ae05545978b2102fe142a3fcc7290ff120fe386883e9bdb029c24581269bd719043804de58cc21cfc58e8b829b2b2dfc763882d06a6365268dcb83163a346a6f1c2df02113466019889290db021c4364171832a05c2454c2af024102a65c183b91a3222a411880a899e32e0c116866119e1378605282af07e91b9647086e49bbf18547c94d959a963c4c6b88f23179a207c4378f8117c630747c7882b1b29301e41286b48a0f143460385069bbb058c0ab4ddb96f603643684dd9819e036439d4dd78a92323213bc0cf04ee1cea6eac5b3148e1f2c3804dd3805e0b026e8cabf1b9e24e439a87370d362aca6e7ca1b1272282a6cbc4931b2d37361d1810b0f0537261d1810b0835371e0a381429b8b0ccc5494ccd9db60e64084836b199934ee181802d14fe335c69d4dc3862636f618787008a2b14542898dbb8a822aba6dcce350865281e49f8a0697c3044c23c4a07940e2f825d6c065175936de6e48c9e989f2ab46278aa89b67067c6654cf386b633ca5efc52917bd36c65bd8a0b019e0a8c27d4daf8782365a6d5c30306b6287467945bd8b7a37026ccc6fd1b312f7e2448bdf058136a67728d4a908f2e0c58e88470e7d369e01d88c09b4b033c6464da393b6122c1954da180e601fc5b74d9f94361dda6cec03d0076256a6ccc83715310c6e1c3831a9b2f02842084d958e723e7c7c986b31f421b0467c4d938c7e37ca6c8c7011b1f29945564d8d8c7e1eb24b6cedb1dba208c4b68b8e9b171acc6c4c6ff0bb5361e75e8ece9b0b1eb46854d839dca352c78643959db60e5476e4d818ba62c3a6bfcb7f05ee0e1c1c048259b7e370410c82d11049351e6f98dfd175638146a34d7d9e323c4c5694d7b9c6210326bcc63f1be63812557c41b19662aba569cf23103e21bc5f18c1d10561ce47c98fa10d822b4a6bbc2fd05a528fe51f8ab69aeb32cc23c46b78d6e1b2a06fc0df014204826b9c5a316fd35c67878f1f084e3cc2195c09b174d032602580c9065535be14f812482e308bc0b846a78d4e0b026b6cb1d14d135ae597812a9ad302941fa4d67954a2ef45054c778a92282a364c6c918ed359650d893914292ca65948b23171d0c36463830c8e1f1c3c41f46e791c61b9c61d873c86a70d4c21a87c31ac70e3c7584d618f821f0a6afc90b16ed357641a8837058930a65c18b1d1851356e49c8ab49ab338444508e12977f2dec4268bbe9aaf2dec3df88410ec923be1dc846b11dd35563cb875882f71444286860f02f5354e46f88c49aa32dec3df87649a9f2cbc1114d4d907608b43b24ad59b5a2b523c0c7c70f2e1e0245ccb830c4222e4691c6b90be52b565928ad48d9f20ac39c86ce99f3170c37f8cf895ab18fc54389a2905b3b1c5bf8ebd1d9e2b52367cf931f023e847c786cf15a52096412882d0591346e41c8b410e8527360b281e29357)))) (q (q (ReplayFast.packedGroup 6 0x269c7c985d5163a20e47d085111b221b0429f81650b861db421f84950802073c6c48dbf0d66114c25449198e662d523c2c09b083912a666e8f9e84a7286c49c8dcf12322adc5958abf122a313c3c08a4912b6094c11287850952308a4f3cb7b0cc200ac6e780cf16ea00ec14581591355272e5fd89a693932ec427d49c7968628ea4d5caff090a0b024d3c6210f150f161e28a1c902f272c51689aa8ff7004c0078b808e5b005c0098c6a83ab004c00a872c837f075442781be889b1fec226435186a21132405c7fb101517061a8880a887f170421f442d8b8210b23a3c747102d266e3a38f1292d71d1c78843c387863522192c3251a9110ce71b843292bf372c64f494d945e32d2487cc5b170523d661b8a66915f20ec45745ff8bfe2dea372c6e516f51b9e3738b7a917308b468148a38e622a8a13fc27f16f521be212862f0746124404e8303083920b6259819b0afe289219dc9430675191e4c08d9882e313140b843758c8e0dd23c0c8350f01207e47a895e8fdb328c5bd43ad896e0eb23ddc4cb15151dce4c2890e8e370e944514253847a094a015c1a300551bfe01a8131041a011403846fd965e35bc5c646f9826604d459781551642155428846cb8f9617fa34acb2f15e9169e425871111be169a348c13117210bc617882d28d0b122c0924673852a0a2c3b2466f8332065416041179696237c08b466791be189641988c48bff237c419873a8bb7386c3d745b98c0e1dca291ca2f1ac909461288d6a86e30dc41b981208a2b18fc3d544e9943624e450944418d9a2022206ca2f148a283a1f0cf9f0d821acc67c412796961c4c47581178f3a2b4202bc1270746015c1818b7e80af015c08b8b831baa2de461484d10b661f2c5ba8939155a2b2433e8a5f14ba210458e89c5024e1de41f0828b08d213e41f28035026230021f0c8df0a921cea1edc9e708e50e8667584f8854b1a3c298411780ae2de441983a100ae2dd409384b50b661f2c08b82a507b60c0c5bf43db8c0e124c31083b90f961c0446f8a5f14ba03342ff83db0a921cea152c493019a0ee40c286610c8e175428885410e66145446f874d052a19ca08bc1170b622dfa08bcfd5024e0ee43108117054909b653e8a7915a1045e02b812704da2dd41d08de716f22dfc6cd8329064a1fb46a48df50fe634a41888c69193e37c469087fb0cc2389c71a8433089a16cc3e587010c8e06146d68a57092617147be83b9096a188478c8fa90606293408b8cb31bfa2eac342821d0dea237c7188eb1158a103458f8ebb1a2e32bc76a83e1086a1d1c406882d102e352c7898d711e46207c437844508e61ce441888530b8210fc2008bbd0bb63e34220426d84da16c45bf44e189c213a4217c1e317420782136cb7900ae049c5ba842f0a4616e437e88e3127216cc13687011bb225c418988850d9a0c5401e899b08d109b602b812716ea10bc2918b7f096a16cc24883b90c4217cc4718dd90f4609b44a38d3b117116e61dc84b50c422de42d985b90c4a1c044b886e7045a21ea312c5b90772188467887a28b73238c1dc89390c422de441f82a5163a2ab4380831315f625c436683150d76246c4948951129a0b244d989e9188e2dfa2cecc69193d148e3e58056885f049c21786610f4510be3e5805688073b9c6a543a180ae16cc49c87cb189d0d1e5ba803b0d2a0d1a1a9c2ad0e990d1e07f828b0e99090e2458ba6824f24e450d8a13093e049c121428397060c4c6144243814a18bc5bf830317e9060e39c896a82a325640a8417d89a212d4614412780ae366c19483250fda35246f38df50fe62de42d98dfd0dea382470f87fb16ea345c2018c69193e37c45d58e3708661134093817d1c4e38c42068c131b9e37443988f7d1a52295c4d187ad0f761b2c75e8caf1daa1d1c40688171b361cc452b8d2913461eb43dd86cb0b8a1cdc39a8f3d1e3216cc7d487cb0e022ef41898f8d1faa1be44168d4a81b704d406d417d80ae1f2c2d98dcf12721c0439a873709760c4c5c186210b950566145819f1a65049e6cd8329064a1fb46a48de71bea1fcc6fe8e0916f21bd470f87fb00ae100c6348c9f1be22eac71b8433089a345c5ba85b3024e389c718840d1826373c6e887311a52295c4d187ad0f761b2c75e8caf1daa1d1c40688171c4e1bd46cd87311a52268c3d687bb0d961cdc39a8f3d0b663ea43e58701177a0c4c7c68fd50c4a20b46a5412780ae09c42d987cb1b9e24e438087350e6e12ec1898b830c421e2a06dc4b51642149a02cc7cb1aa5015e2d980db16ea015c02c8c670fa22dec0cf81a30e0213441a98b7e80b301645bf40e18dea386a02cc05701b6115c5a2405796f62dd414580db0c5e03845c185b31936369450d893917be284c05282a3093e04840938b4d068e04d4099868f00ae134425d87d119b1015e2888243030a015c2ce819705061c6c0be89ad0602104a02bc055051616cc0c281830cce19bc02c83a100ae0614181859b02fa104a02bc0570b72068c017815903c9090e49c862f16f618dc13c87d1034626b4554830114a6090c298417d830605f45c643538c5e0c0c2488dab065a33ca06dc0e116f22dec50d8b751272036c6f38dfd0a46100c7148c69193e37c45d58e31081a2f742e28f7d0dea366c19483251a9237d47048e1f1c6a10cc609828b0fda1fcc1a8844d1a36) (q (ReplayFast.packedGroup 6 0x2d244768752878b0cb41e2405780ae30445bc4237846e2f72034cb750b66015c03486f30a562e0a379cd7300ce2b243e583c68a5721345a18d2716f10f86564815195662ab43e7831280d30544034805718222de20a8c6f916f60a2c71485b31e7a015c3798d9b065236b46da8dfd064a002c3848d73046e019c7d48f7d0b0e1634564858f19f6171425a8eb10dda326c49c80cb12be34a45598aad1bee2dfc7638a571602294c52e87d11c121fcc2d68f8d061e345c1a5827d050e270c2e08711194a0ab45bc8de70a5605446dc851f1af61bd475e89190f820e6458f87ef195e266c40787c31b821d1c787881d1e4a114c5f18f351e6220ac60e8bcd07c11c2602b8c1116f10f8639c8f811f263e3c4f983e08df32dec5c184b50c42172a02bc0570b462dfa295cdfd0a55144e4128638887f0d2c3d6440181421e0a1eac70911290f3621f8400878f24e4556406796fe166c2d68237096a01a40338b7b0516032c3038cc90a12036c67588690a4e070c42a827d08e211ec4da40679ae6019c5bf859b0b5a08dc25a8b7900ae01a46e780cf0e6a1cdc5fd80db0c0e253c1e683d51605019e033823700d22dfc1e38b7b128e115428943c78df212d41e28b7b01b20a2c1e384471762376c4f385d9005e00b403b85268df306cc289437786ea12d44d58463053605420d9c4b5078a166c2d68b7b01b20dd411a86b9176229fc05f837702a206cc63d4513896a3324289887a817f2dec06c828b04fa279c05f89c080cf237c5bc88330f9601a40338b7f1bb2125c1d78a5080cf08dc6b984b506ea015c5328b7f0b5a166c5f889af06e6034c22485230df204a40338b0294cb08dc25a81610a12181a291c7310a4528ee04d8128944b1ae42364a1d91be20cc2fa49e99166276a4f3cb7b0d72376a4efc4330899272e10a82c693773cc4239446d819611b24d5c0cd17d111064718440934f304c769478d9bc61a2a118c2310f19181614986048beb1e4444d85f492d3307c44a49199d8e2dfc75e82d31d9e3ac41c78da8846f35cc11b4915906600cc2fd40e18f5603821fec0c707f9114608982c6885b10b4228483796f612542ff4785849a3c8a3b6cb1917451ace581847d1b3917d644a8c1f1235170e5d58d7a8b7b302c2fa4567863e2fa2236c28b032e11b213dc3110dd90936774896a847b0ee42b34237846e16cc3e58939189d08de034805716ea2dfc2d9823716f6036411e86d1128e12d41e2827b152508f63e88701189e134452589430e322dfc16683c5176108de48a8abf1ba2373c50d893916f6033c6278ab71b3a0a2c3e8823d0da209f434d8b7f04660ab41268b79046e308c4ef8b53005626aa2b3c6210be514ae5bc8de70dea3612034c56700d114667c18f8f1f461b042e1843f0802362435985c51f3d12a647986e6892b1cd42a488f3196d112e2b3806887fb0284094439593362b4a1a3cb2f160501a60348b7e861b3c9479a42b1808a1a3a0aacb2d184d01a60aa830d16f216cc3e587010cc217fc0348a5d14be1522034c2b102aa1f2c2d98939155a2b245bc8833061a198446f874d052a2dd406687010b362ff425a818501b6181c5f5851114ca144c0b080690a550b4e36184031d8e1f02034cb7508b6112c16980ff020200bc034430d8562055402b85b3030a2dd45bf859b0f96156456480db0f96156455c8ac9158624e45bc8a1b142628b45148dcf019e12d4419898f061a0d1c50d8939142628b451487cb16f215645618ab9131e237c4198ac91b9e12d41ca88ad0bf6059428483e8872b1d3446384ad0db62cdc3b4854319910d1e581808b0eda05942848606861b28b45148b79131e20cc5918c1b061a12b2158c1550f9616cc55f8558852f20cc46f834681b704bc099813101b505560aa8b7e84a716f46df415596f22dec3308a1b12721ddc4f380571426127c2d984b51b9e033c324818504a62dd41458155054636c43e88aad159219f448c8cc882ab279c7588e291b360ca419285b11b5a36d45bd8661143624e43bb8d2906221bb44af8df716ea295c1a58df31c160ac46dc8b1f00161fcc2e0805714263b1c769880d0b66192425a8b7904a61bd424f8dcf019e2fac5ed86f31f5237f46a38d7b1d762b8c76787471bce1eb468587c10806055441b82971f1a14642888d1c852f269c2ea85110a8233343e18f7d16f6198479e899b103a2f8c2e28f0f1e4a3cd460e873910622dd452b828b1a2e2f6c7148d9b134e3e4c2f085d50bd63e8428886c10a7e15042e1843f080236243598f9f1f1e3e045e68f3108a608641d0878482ab061402b85b316f6198432485b1127212d44f38b7904a6286c5ba8a13093e373c0678bdb07fa3b6c76e8969072a0dac4e587cf04722ab4564867d02aa042431682d1052d0ff602b85b316f619842d88939096a279c5bc82530de63ac47148d9b06520c946d68db514361ddc69483110dda257c6fb8b7514ae0d2c6f98e0b056236e458f800b0fe617045098ec71da620346a38d7b15c61d1c75d8ecf0dea37f46f387ad1a161f04201828b1a2e28b45148dcf019e2f6c3e18f0f13961f3c11c8aad0e022b0c55c898f092a3e3428c8b4b07fa29cc28888db0c1e26ec3b484ac892b2dec3308939096a2ab4564867d1efa3cf44cd881d17c617147928f35183a1ce44188de70dea2f6c7148fa91b36) (ReplayFast.packedGroup 6 0x152407a82cf0ee1038e185833116f22dd44a18877124625fc420873109e6127c02988af061616a43ed830b06420cc44a188771246033c5bc8b7512fe13cc24f873100a616a439b8735108216ec46480e30eda28a451686bf111e17ec0b280e706a62d9409786690d1e1fbc2e6850a8fb704e43ed48af9a4e18c43f78a850ce205cc45747db8c420c0c3fc872281cf28b43ed80e690ef0c2c1988b751436250c2d48b8310ee13cc3bb849f00a61dac3c981390a7e22be391848b07f9223e4c78967069d1afe41988c91436267c48589110a921df448a85fb0d7e263c565892e90ef0c2c2d489750272188418187230ff11ea63988624823b04741bd477181421c8a334c12f09160e7c17c837a86171dc45bc830b09a2118a185c77117062de4334897f061519a63d4877117062de442088c90b522dd43348b790f5234ba334c05311ee12741fa80a712fe06b449686310fde21dc06580cd0cd22b9a43bcb59024a04c424588278d1e1f6617c85368f532dd4067877117062de442088c91a4e1cc431887ef0ce2127424587bf06a5177e2488049009e0d6c55740f9824a03e4245439f873e27da2aac0a7025515462a88555165d02de05b850881f303e42ef40f5932203d21a9c0530c120d4c09240f981f20de23b8cb790ee2197c3f64771897a245a312c8e10c490ede3988d2e830b0edc0c247538c36206a396c2b30d011b560cd8881040d1a260d482c08b330a644a540e794362de4514879501cd091e4c7889281cf2de441988c90f7a242c123895b01ce258a279c9431436284a12bc2b30df9038e2d482eb01c62e0c12b894306620c844bf8a1b12461ddc509899f16ea033c39b8735093e014c407884d0b5e0c0c25989f106f6122c1cf8cd31781118e5c188410a010c2e5c1884105132c743a942578b521274029830306f106d65c1884d185906b65c18841185d059e49d86d482bf0ab464b40f586a60482071c7bf01c5039e3ec85fb122a259c4c740e396f2232407180e916ea20cc19a85a901ce014c24e80f50fda032c1538ca9195a0284391815f101e122a0afc15f02ce1cb207ac1ad036a0ab405083f481cf20cc39888e11189038e071865f0fda2de2071c4bd01c62de446480e70b52038c5bc88330e621efc46487a909e6373c6468d51115e260c61240e7893a03d412b8833093a014c3df88c9035a0ab407380a107ea2dd2073c5a9036a039c1bc4257893a014c17585a90aea2b245f28a1b129a290c18541ad83621d32071c4bd09220ee45bc88c905d616a43df80e30b522de446483b910661cc43d484910aee2dd437c88af104e066c344828904ae28043fd8c7a81c7014c07a8463106623240d88d51035a06c402987bf092227e43a68b75055a23bc06f80e288c716642ba8ac90af62f942798b75135603342318a4310ee35b45ec87710c3e1bf207ac0530b521e4c4f8862109c631bc447857503f2033c07a8b748f5315d40d88d508f2b1cd45f64785945e1cc438e430b90ee373c6b3830a836b06d43c2475b855a1e522a9c5530eb5038e02982eb0b52125c07180e706f1038e1608939158e06d43d480e293e7134c2ba49e7842236da3b5c62119750c2e39b87350a920c2c61b876a8f5f014c15787ae938323543a64973826a12c2060c16d0181253e0b68206911f1efc2ba81b112e522364468c3f111d253618283789233187c5c648ed829201c244ac621150921de62489810616199436a468d893e16a434683588ff7187c695468d809e012431083030ff632ec346848912991a166f88b9f1af503d607a8684827318843fd40f581ea04e41c24825825e3272407c0f502720dea3f7c16d0a8227623b6c84d10e61db23e1c7570d211ebe24e8d688f0b06b41604783948e2e92070cde71be203845bc47538e86315439f4709825e315a37cc76518421d32379ce1b086518fe1ec8dea8bb3064c163444b89a22aa2223c03b08d603fa1cacb2f171a0a7c09643698e26224214bcb83109a2d0468f405780ae16c45bf427796ea345c680426d8036006400e89da847b342c37a8b78844f2de431c86f51a1508766c78aa88367197c4bf8b82830f089c4ad4185865a35da06dc0cb13f9015e0c3805710662de202bc18711be08f41b48b7f0f9609dc02b85b30b46166c0c28b7516f21f2c2ac8abf1592036c14b847680af2de437a8dfd1b360ca41928de71bea382470f800b0fea36b46da818716fe168c67d86ed12be37c45d58433089a3ac458f8057047a260c4ba862117d61f2c2d983690ab22afc25a8ac90cfa06cc40785c51efa1c0446f84471e7a25fc7ea8f191f52194424e84111966029c1368f8d1d8e3b4c7748747072a36a47678ebb1af61ebc71387ad0c92087431f4447940a2b121e2c8df052a1d321b4c05706d2260c53d4377800a00ca1b4c97f00ad08f602b897f170508de08482d10d15061e02b818712fe12d45bd86210b9506ce76d810906d232ca0c3c05712fe2e0a05fc7851e6901a66bd80679be22eaa02bcd73046e015c22585b300d22dd403386f30b0e2b2405f8b7b01b20a2c49c85b3155a1f4443b863d04fa061c5bf894706ed02fe225823d16f608d45ba80d9051608dc1ba84b508962dfc05f8b7b0896176437c8b7e817f16b41e289470a221ae45d881b3005e02fc223814301fd08f625a823c8df3251c0d9452b945a))) (q (q (ReplayFast.packedGroup 6 0x17be41d85ee929b2cfc4a68c3d0ea12fbe550892497db2f342138f308bdf17bc3a84beb8cba0cc45ed46a9855a0a9c1da45f99706291c35445bd970616f42fc4be9896a2e425f2ca091426033c51186a697bf0c0c24e841c97230b1c3478b9097bb1e7c0bb888a81e303c407b83f097b70ebc4854bd9855e014c1034bd38afe19fa353cb7509161a9c1634bc99a6e2de248cc61312312d560678da294cb183c303887690c7058c104842e86b30c0c431414382860d624e3c01f00320eac27c8b6e92130b1436689088d0f021434343c3878636fc19283291b362f4c6e047719706106c31887708fb723843ed43c5878a2dea4c1c01113051fae4c589c68d631fac35849c993160eac03f492d866224b2279c33109e5111e2238b748c0b11ec30246cb8d962dea4bbc9771abd178e5c185e30be51cf65c18755189a1cfa1dac73d16f508c61da823092cf031c53243c18112259a068c3c1046a0344508497b85262722428c99510a125a64b488928e930ab43a448bb866622ea37cc6f916f506a619a81a88e1f25ec387443b88763caa4a6cc35170524ae00e801904312406011801f0431173e5188add0b9d03be56c890081db03b4077852c83073df40c148e3807a03f22dfca1514321b8222ec881085d113e58d8b788893143c5aa81e281471b846c0408181020cc45bf408188b6117404080a316f62dfc1968333135e26b45758b7486e70cb419989ad065a26bc5d88cca82eb2b1c3db8aac8153291c56940a38102116c22a8bc901462e0c31385f3045e26bc5bf40a397921f2c040844f0892115422e89430d8e18bc5bf832d176e0c0c4d780a9059e05d42d9836106e627641e3870115922b1c52e854902c2253447180a311c615243e5898b0a4628bc5ba8a1513ba2e644a8803514c223d42df891312562de2051caaf014621045bc494d86da0ab4151873d16f102a64d783310f960ccc47386c710c5028e462873b052a2ec402e408196fe2f6422a801508b60034054844f08ba028c040884116f1028e22a801508b60034054844f0f962f2436383030c5e2edc051894d09f12f665bd8b751a112f263e5844f08b6115422e894309a203bc25d8d0d0b662dfc19988e7180a18bc18180a9014614bc20e816f09f202044208b788103028c3e58bc90f4602045ba4bc98d222dd2020c38300820de2133cb831682099a5e0ca471a6d2ece3b88b82975b0c4c1658c02975714dc5e48532969f05045a74ba1810a2e7e25e891697230b94288443b9e5a10dc21d4b8190822c6c3aa4b5580ba27ea5a9c08b01121a3c0bd4a7396ea00ec539414386622dfa0a0c1431b8e05043474b4f997221543474b4982e60b0259bc4b312b21612596c12f10a9039e25986630662039a595c469010e0fc2591c2d505e92c663aa86a90c1e33b2285c2dd0a15148e4ba8522961710e44d0473d8e7a30ec39d496592ca2ab206ec08701b927be5bf85b100a627bc6484b018b06369a57fc49f09221c721fcc07b175a0fe257dcb83131606d46288aee8463021c11846b181161ac2091c49d02452bd62688a53156d0d665bf849106b12b9e17c8504937b1efc4de4ae3893e124c5064ad3957e1a82565cdb70e2a167255bcc5f0a592a66159810a90a3214454c4ab3970620e45a084e48fb3122c39987d895472b7c5298b68904f209c1634a9386062a02171c2c705c6149a01bcb75006e04c407f40c1858e1a3c0604a8b855e209253eca2b171d17ee4bf82e50bf529e63ab82c10096088a335c0650cd502160428b7e94e72dd4089848b10d11c5e5ba82091102122c353c089160502165ba86a70bd617842f6849d03aa1a2400780850e2e0c0c20e46898e461a22533c55f18c929960498082947715fc6674a01963621cc58740858136028404249fd825e28ea48ac08716051c5e2f681d5084a02121b7c209041a220417d891483ab02840ea42b986de0ae438b486d8eae2cb443682c0810b021416046a7981a0b7400b8011002a1a9c5bf49f796f6231c46a876693df2fbc1bd49c988f60afa4d5c55912cb314c555488f97061884441877485b30b644d5434f911e25941a749ab8a5235da4cfcb7508ee01da41ac8351aa9260e5858c16930324e45068b750112051220bcdf11c16270a1f9cb7b0516272203fc01f0032026c27c841680db01b403a83f280f301fc03c83f284b30a5441d82590ec925f61d283010ef1259e212809b025e03124b1c05506b12536317841c92972b2456381e292771244497c303196524b64a18d30922b2abc3364911970625fc39f490b88d226aa47bcac11555039624b80e519590cae097832a84b7059412d48a9813e22a2477c2e5110122be6948a5716490e065bf837b17e60e0243bcb830abe1cfa3edc833110d1d26053874902411ef65c1884d169d1dc642687508edb0eac1d187768d7f07940898d148d3f2e0c4c5869e8cd321341a945fb875610845cd45bb89f22e6a185c8e70cd90afe2c689ee8577193c32d8b8c82771a3c4ac8045053e04ec09240f58b062a3a073c57f151d038e5bc80e309a212f423140e386160c845bc833116ea250c50d85fb0eee282c46485bb01c613cc067883301ce242c4cf87bf05761ebc4198053093e03d4053879d11be234c44582bf111d17ee185898112fa1ef45bc88c91066199c073c49d0e62014c39a80cf0f7a) (ReplayFast.packedGroup 6 0xb0424482db85b635da1f4c621095d0f7646f8bc487a718842f2433d82e615aa19dca5512ed0ae649c82b8817702ec68a403181aa00c44c142b98f7e2592147c6550ff509be4c5894c84b72aac586831284ab063c0c686f70ff5019e5bc8de700cd043e1478678821b058425c850c81d3291c12a408396ea04bc682405b88d22bca021c97509d10096119876280231cdc008802517062d0c45a8735062632aa012c7370e6a2dfc45b88b5004a010c041865f16ea06940218abf019e22d4008802503520a2c2a4866516da0004486826f050a016c5ba8087062e043c359886880b7016c344408398122de202dcb79059e2db4263805b140218842f1405b8c622d0c2f14043898e197c12d80cf034a2f4c2bf860702f600845ba828b12f62dfc546832f066a1ae4353828508e20aac14d89b5166e33240b083c912ce1a22012cb7504b6033c5bf81a90e6a1cdc34d84c70cbe06945e9857f0c0e2a340bd8313065e008418086a709020f246674011804a010c02d8083002a0004008891d01d218845c186a316f103a64be83dd111e12545bc408380b600945ba828b04b6033c0d280e909f2020c51b802f021a21a2041c25b01d213e402d8043010619445bf40e980b6010c0748b7503522dfa074c08301d21cdc39a88730f720b0416787bb16ae09ba074cb830cbe131c69140838e6e1cd43188621170621cc3dc84cb1765016e02187370e6a0eac1d38b8310e634dc5bc4043804a2dd4145825b116a22b4067857f09661c6c33f805b07520f4c5a9833d079605ec667812f00860b0202dc0cf004a1c6c2bf84b30cfe2dd4398805b0e6e1cd412d88b5115a020c134827101ba03a401082e514b6330c0bd8b530be60fa454440e996ea15fc259867f09160b1c1118ce917522dfa041c0250afe12cc0d28a8d16fd016e5ba828b0966197c31084ff10f6122c35c8043805e21a2012c25b019e1cdc5ba828b0ac6113c259867f09f2010c32f8621074e13fc43d8a7b12fa1a9c11a80248087113c259856300961cc415c8b750e6e1cd44a1825b116a22b4067856f12f6010c07483a50f31010e5c1867f16ea0a2c4a1805b0cfe2dd4145894307520f4c02183a907562dd45a9833d08e20f2c28889b50675016e3cc8be705ca016c0bd86a7004a098c04d80828f332e0c5bc879912fe349c50d8a130c62127c66d47998cfe13e42f98cc50ef117ce33f84f916ea2e6c3078b8306261192012cb751286122c163886919d2009422184cb85820b3c2af43d385ca0f24353433d96ea2a24581812f19850cee33f84f902f60fbc2218b4c8087010c1e98025199e0b0202dc67f16ea2f9c17282e702f6122c04d8869044604ac01289a50676016c19e444f889e2dd40d48b7e889f113c1978b7e889f17cc3dc82c1034a22d439a87370be621cc12d82cf09962d5c2a4890504de293c0ae844f060a13e43cc873e8f732dd41d480dd16f208d43514799874e1de22f9cb830cbe131c31083a70be608cc11a872316fd1a8e39b873510e612544c98d3689ff18841d38a5a87830e9c39f42b986622dfa137c6b91791096e0678b7505162d9465c425596361cf20d9c4690d4d05ee33f8b9080f3183c30381b480972dd403c84b30b4a27c4025882d128622d4067817b03661cc439a8737054e0304310890506262e0a0d9c0210032033c398832b08861a9a0bdcb7900f2012c1d58a7b04aa12cc2d289f1116a033c0bd804b075629ec5ab8079096618c402583ab14f62be46268af10b4a27c445a88ad03660eac212865116fd06ce21487b90efa1e620bdc7310e6e0c4c1538c830bf6122c6548b7e818312cc2d289f10ce2030424580ed808a088a025cb750e6209a403c84b30b4a033c4f880ed009606cc32f8079096619c431881ad16f103b62458ca916fd012e0258b750e621cdc39a865f170609c4134825d00f212cc2bf85a5116a22b406788b116f233ac33f826f16ae0eac4c582cf01ba03b401085fb0a7e0b943388a170c1e16140bd863117ba096c15c426f8966012c2bf867f04ba033c3988ceb0e6e1cd432f8b8304d222d41898b75117e2e440978ca916fd03b624582c714f20f0407684ff114218c43078c7d04de1a8a2dec63111a1132646882fb144d012e39b87350cbe2e0c4398b79009634da180cb830d7216f2076c12f084a25f453c404b84aa01e445a80cf116e097432f826904e22e0c398873713162d5c1d5887316ea03740258ca708c9012e1678b750b4a296c07682cf00961e7c3d38b7881db21b4264830112fa2adc1d0404b8b4a03b41608a79009604bc36a44a189421c123ccc87d0d4511b639186d680f315fc03c865f034a2dd42368233046a2dfc2d481a90e4627ca104c79b191e217c449407996f215fc45a873517061cdc26d820916ea11b445888b708c616bc5ba828b170606941d5855f16821d5464185fb0f3201e227fc3a505ba1a4c27f8b9a8d270b7434940798eb2146c0b2885f116625bc4f18893135a0f0416e8078841315fc45a87350e6e1cc4138826904ba033c45b8b751706136c2d781b319d62de45c1855f034a300c10487991399300e27c8b830abe0b3c1d580dd1706300c2fd8b9b09160b7453c4c038c1e2aca550caa1058127363ac851b13992ffe30785d50ea92ff65bf849d0606324250bc4b3142d2fce31184b5176d1b465bd8bb10da1)) (q (ReplayFast.packedGroup 6 0x1fa41928df50fe6032c0608a43082e1134219834b01c109d63d981190cbe118c23b825d119221041d58a9d0d660b9c23b857d1082032c259803716a50466563811592722aaa033c06719f61672033c0671c52366c194832518be37dc1a88db91bce105a033c1151b360ca41928b871bfa33ec2ce89c3089a019c2194115822a34a452b8d9b06520c94188859d18be345c4d180e118c6277a08ac58316fe0c7c6e2828b0196111c08a811908d600ec2ad834d070e204413a819f06b6159a2c1c28b0076032c5398a2312aa31144a980fd01fe046408a8c690b062dfa634c7310d421f2c5308a5f0626096c2af874b197929ce4fa8b7f12721db45a24583834a160c1908d7f14e5319e166831298cb0c443f44c639bee37cc6904c6182ee31ba4e5cdfd0dea272a52cc12f0112041a2ebc8c9106623f42eb8b57109a2d042a484d314b21d4262fc00b1bee1fca62dca530f79270e6fb8e0913850e966948a570611078e1d281e298af002c5e487f298ab0c4c35f4bc99bce37d25c3cdfd00161fd43f986f51bd237d25bbc3ad01ad2dc652981c48fbf06540cc81f913720b0237cc29505161be235acc71085d056e0b9815a847b1ad411e41839efa20745f187df030515a62d9856915592bc64648d5688fb2dd423e81008383070c0e081049567125c45446938d261a2251dc7350a9230dc5bb48cf94761a22340c2b3094a1a02454c053115112ae25584ad1425134e26988ce91df05840ca8ccf11de10ba500c79f0ec524d625a867a8f4f218c24544d389a62dd226dc4210919134e26981a916fd134e5bc8b8709a600443f68b7889a724d40cd84d30e6e1cd4398884d1682033c559857f14021cdc39a8ab309b621343cd87d30f4d28062a48b57000228041608a3b02c22dfc172842f093a2bc249ac7350e6e136c426879d15662f243ce88df0e6a1cdc26d8993126a247c5bf8b7118c61f2c11f4bc98a9223cc3d34b87802600545e48b4104621cd439b84db16f2213446f879d0d5e314c5ab8b8710ba1f2c3a64c538f8a1d6442c874c984b30942454b7184621f0425f822f0d11233e5298d0c800f233c0034ae581960a8c4124451874e16ea170c2e10b06114234ec6210d3924565ba80d71229235641988c711a924c65c183130a011f060428ae48efb1c6449846d980a22dc235fc2c50efa1afa201c4031d8e1f02282c5b106ad0f7647587970db10bfe17f8504839b2aac4a18356837707440dd81cd16f61f2c2a483dc989b021c4f54415812e1052625c32519f61fa2624c79f0f3a225626388949567183c3038ab309b62e0a19bc3370e3514c60b785410a6130fe4d68ccb058130f66158a849877198c1104c3585ce15f425980b70a4e11e46834c2f819e0bcc39d4ad995b22ae455a4c2d94be29745528c768a371e5c28d4c29970625e40d64c279d8e2dfc40688151ac62c7a612c01d05ee1222611c94315a530864d78040983f13544c1c2c10e4600bc4c145af8abe16ba1abcb7f09220d5a60dcd550589305e0988035020d256e175895a86d32d0c1b448d996fe125c46c4a618f9e25045304c0d875610642124ad588321de4053863111151e8e3d18b7a948736b438a8abc8ff7105c6dc46ad8c6217843a842b18a7e1504245849304462d34158403f968220e45298a430d5900a6014803f03bd1eb656a87ac8b6f16dc3fd4c0b955e14da604c7cb18e90d2e6948b7514ae0d2a601c2f90a7e2eaa5edc44316052f261d382c10d720372406c80d1d8e3b4a5e2c9af17b51bb667d86ec97670bac28447178e2e253c3534ba980a6125c1fa4b8b89c613b42174b658b662b7c5be8b7f11022f62096c12f013604b23d1c7cb0f452cc6011801d0b752bc6195888083e707cc5c54abd9b6a36da546c4d1098e2aaa47ec8df11f91e9e16787a70eb20b040b286928ec3021c3b0431b8046007418d4a7b8042008c00e860717d129561988a4f94a6343251fc10b09f20a440a38cb8946f2dec4708766827316c409c4a0f9706188425a85ca93e723ac3898ad09397382470f430197060ebc30383ad060126960208aae92ef2e0c31083a70ee9259e49c8ad2905f2e0c1d38a7a905336fc6e08829105e2e3a4a6c421043e272a46ac8d51189195e5118a0f0cae26542f94945928221da48ec94317f90de602a8943060612442d88378922724e451f431b89f20b8418d48bd957e356a2a5cd2508c90f4e1e98b8285fb231c2a5424f8c621e7c1278abc83c70bf445e40b98092083410340b5816a02e40f148fb929a2e0a46ccb7f05fe3242460c2c900661c2c44b42f19092016216ac2d505e11576268855d1a7122ae45587008d0316dc34048b7941a312c50540e981d22e0a45ac63118f922ce58a8b310e8522c63e58adf155121b61d3886c8b7316e45c142b9958e0ae21f4c60707d122b652f83130b2a244a447c60f0c0e1cf243ecf7d0e7121ee305843d07dd061616e818490e70e8c47d42f381962dd216bc2d705e51cce30789c48a9723641b245478e66151c2a58b2e90db181c53547bb858e220401a88c08f7324e469847998f3e2e7235fc9451aa91ace30782e70ddd19e637a8d0a8ccb0c0c5fa45f3948a199450645e596ea006400e80350d7e32e22f1c67f02f6158e01086a68a1b03340678a08899719c416344af8b46131c3c94489874e13e420e444f97ee) (ReplayFast.packedGroup 6 0x288c2348a128adb13443e8856d155125362d985a3129926b6564857f0d41268e4bf8b0e8e8b093456b874482bf057c111499b8c3a18445c6435d85ce0d72373cb7b0e621b9a4bbc57f10c525ae2d28a1692bf12d4338495586f60e042d9894d8f962aa249bc9cb1bd2105a304c2f30c1124be75d86a48ff301543fc4915858a0f64647478b854e32a2343c3a7097a1a1c3c549098c1e2c6c4bb42438926090a361cebd0d8523b623b83e891b30ea466f48c395ba2d1a446c8c31705154e10b855285eb0b0424382f490fb1884497410982122dfa406cb7f06622ff220ec41d0e0d05be2a0816e8f8717445218d9a82df05bc29747a1860618bc24e8ce28e4f02945ef46979b5a1e82319c745083b3b1c767437f90fa26621b6c37f17e20dea0dfc4970d21027e04f80530916031c319404d80620b02007c00f009a09c45e882f319962fbc5ba400f96ea003c00684bf0d110136179841d036e2de434b822917ae08ac1168b83124a01343988a53037d0136026836c8d2f0bcc0d2872705162dd20dfc9390b9e21043e58b0515b2231c46581be883b118c5ba41b796ea06da0dcc1b9005906de3e18697060612cc406841d0d1e168c1ac84bf1a1213540db802d12491f0e2d184b306b21a5c3918b751a111a5e18184b3101a107434785a306b21a5c24e8041065e1f0c5ba405f80be350a34bcb7b0e621f2c3738b78886708b4219441d813a00642d184b306b218bc1818531097e13e424e841d07521a5a2bac65f097a15d23fec8910ffa22323e2c7c5196d1bb6262817a802b2dfc00b8015135e2362076c13101d905fe41d82ad02fd17462e88db712be2f54376488b910223b416342e38cf60b8a43fcb790dea338243dc83316c521d61088db6909728ac50c8a148ba71b842e98754908708446c64811874629aa406c5a3175502ce58080b3170920265bf872317f91fee5bf830319f91fe602988088f93188418187f888831f24220469796fe1c8c34b82c08fe31974075436780a60d9a3f4c83b114a1ae45bd87c191be222a3ddc49f09261c72325cb7b0e62192a36ac5a50da91ece5bd84d3109a1cea3d8c97f09d11eae3e5873a86230c446db895f17aa09ea3d0cc651b6a257c5218d9b04f51e3e2f78d930e2a366a070c6570cca1fcc4e580e08f0f314c5bd4747947e2dd2184cc6506111d16775896a8e7b3bac4cd47079dd61d1a35fcc1310191ace6098ed48d632c7c40646a5963e3b521e1c3c31be91a8e1e18df680170f0c0054325864a37d2332c3251bed195e192800a8c6f268c3d545ef934637ca2e8ccfb0e0d167667d87e886230c443834583908627322b4cc9318a9159e5da8ad48ab70c8461a41cd8f1e07322a1c4690cad149e0cb87ba86af2f1c5bf835702e626ba28dc01512290b665d88c3e84ab357435f41f5802a0b620c7c18f129907ce0fa81f28313062412a444f8a52113a27ac729121113162bf8c8a89431ec428d446b93163032231c3311875111e1988c2288671f0468843ef97022e0a1f4cb1d0d650b6e18e82da870f0e9c1f44351965a2dd2191c2ab0941068659381a0804b13140124031864600c206ec3a901b90d364c589c686972f045c1434598b62e0a0adc19502b50d0e4a1856886832bc45bd431b8e8a2e0a17bc2f706350cfe386884b10e90cee26885ee864f24dc19d42e19c4e33ec3f483251a520e9452b8acb18be0d444198db918c6268c5b18d9a84df2db43c241bf8e62210427a81bf0b9e29f20dfcb8f020728642d0410195fa379207ecb7f063e0d5a033c06716f621045b180671c4e366c19483250016379c6fa87f306a236e420b8cfb0b39036e5d88be0819301dc03082e10ba1019e07e80c900ce297452f80db1c5204040648a5300ce2dfc67d87e9064a13440818cfb0fd21c84521410398be038467d87e9064a37dc6f3841682032ff46d683c3170e0d446dc89cb1bce37d207ec0c900ce2b1c52e8a5f0f6e250c19f834306820d142b480db1c52291c5bf84d101960a2c33e8c4b01fa2e1c1a88db91396379c6fa40fd94a61344601848b01fd036e42088c90a9223f2064c0670192036c6258e2904ea032c14581a518ae18dc1a88db91792272a06dc06704ea036c5678b1b0f0e1ecc46481bf0cce175c3518549121a29bc2a184af16fd032603380db019611dc064825d0d6200ec07e40c980ce036c13a8b1b0202264c4ca88391c52040c033827501b62c6c32f8bd110721d5406582a31bce032443f86a5064e26b42a641038d7e1ed469483110fd20c9462b83511b72272c6f38df48203197c58940e19b720d4206dc0cb00ce379c070827501b620ec42087a481b7036c13a88c9002223f206dc7f11c52312c6fa87f306a236e44e582a301b5038641c80671bce038413a8bd10192197c32686590afa032c280847705ce2dfc190834b131609bc39e888f0d5a12cc2d18c350f4202dc3ec808910f614ec1738b7508ee040c08083ef1616149a1a5cb7f0a020b9c23b849d0696021c05086ef116a19921a5cb7f0982249424e84bf06420b9c23b857d00760a2c467816106ba22fc45a8585029a079c1c689c913f5032671480c91b5a33ec1e187e918ae37d452187fb06a109d63db811881c3019c13a87b30232197c2318477114609a4464884113ba175c07086ad1326146c2a4866681c3379c3f88d290622))))) (q (q (q (ReplayFast.packedGroup 6 0x65446c8ce9033a24742e2814310823ea409087370e6a0c4c48288bf1a822aac55f8f7d0e7226647e984b50bda1bb40ea87df01d9080e1728a5b0e662cc2090c19d03322dd402a88870ce60ab46758121058e028433788e7100e0b7462785650cf9069e0d3849d16fd069e6948c651b360c443328b7514ae345c2f78d210cae1fcc02a8de11bfa381437a86f3089a3cf40f784271e0a17147d48f190f96069c0d784ff1fa60d2c7be89ef1d621ac430d881b17c6266439c8c1d1e6a3c8c1268ec719ed07be5ba81ef00aa07f44208b1d138a05f433887f7034d07be0f7849f09d107be02a81ef032e01c406787cc83df2dd44208b1d138a05f433887cb034d01c65ba8841163a27140be89fd00e20ab407681210d1e028451f4071979606740cb891d10822c744e2817d0ce22dd44fd874d0e6e1cd414a83131a8227c424582c7006a01c467341af80460084084415f83de07c434541538406084c345414382a62dd406684930286294c3de83b914a2250c2644143828624744038aca828701545ba8153092621040a1815f033206541ad81fd12f611a40d7805516ea033442083050c622bb446884d114be297411c85490cde27ec16e82ad05621442182c05516ea247418288070ad9057e5ba8153092621043408b7502a6033402a849313fa210458e817d138a19c43fb81ab0852276c245815e8d030e8c23487f7035e069a264ca5311610fbe15683ee860b033411c866f132e25f4158853b053e2a620fec0cd10822c740be89c50ce208e43378997056207f40fc89b88473124c06680a101be090c0fe89f0835f1084264887283571fbc5bf41a790821a020c1c841163a27140be8735191224c43b9837507720c145ca866d0a76042a0a9c153030621040cb87a28307054c281815310822dd402a891d030623240d3823902322b1c2688a5f14ba16d413785490ce21d9431881ab035e234446c84da8a07294c0ce88070e010e9625a895f04dd08e642088c9123a2c74281817d138a257c13785b31595060e0a18d170b3a2dd41d289e70cca295c69481531e7a3c647d48d9b032e17bc71382e11a4236e411c8f05084e2dfc4ef8c270f5e16c4758861b0b8629bc0c18fd3096a07ec34e423982a6067448e884116ea015458e817d138a32343d88da504721cd424f831313fa35044f884cb01da2dfc0fc8c6e82a7054c398871d0e9d1a3625a876b10d9054e0a9834510821a3446489c70f7e054c5ba8055123a140c08c8ac709a2297c52e85b50a9209bc3dd834105ca19c44c8863108162344598450390822c74488850314ba375a346c153068a1fdc5ba88410286247440386810976007401180210ce21ccc5c8415390822dd402a815311921b5c521868c8daf0e9c30384db0dae134c40188d68daf247425a826f0b662b2a0a9c84116ea0e9c3fb86d70fee0e9c4208b75163a054c64687b11b4a297c269849f13461314195863110c605f41b78429099600d458746d78c0e136c340468d908223243df8055123a18840be895f04de350452f8a5d0a92200c46b468180aa200c40383c70e022b2452f8a5d0f4e15244d9873a8b6f1bbc07880f381e607920a9c93900aa32343d88da51bae134c24f877314ba0c14310817d0ef219b45bf895512be054c29e85410a761a046d182930df915e63a184b30c622df20a1c14317060d2c5238993132a0f6440388bc86fb2bec5c1837d0606127458d88410696291c4c9899508ca0f645fa87b9014206a44048173187915c65c1884101d10fbe153857086fb2e0c5a083ee83eb07d475e426f8f7e271c4f8848b1366088c156874c834328840d042598e6228da0a1c143181108ee5bf87c9148105fe318866c82870964398838710762dd4470888516fe1c5c263817f06fa096438b805504761f4c0a1826e82ff1b940bf8c2f0afe1b5a1bec717098e2dfc2d8838710762dd412c873111c2221449c80550c420e9c0a1876b02721fdc372817f185e08d44c185b70dae1c8c2c085790d1a2c8c1be8747141a339c5b78a23152a0b1a1eac89d07a91c5e49c8abf0fee201c55642598fee096411c87350d36201c45e42598fee2dfc2d88939157e0e1c41d8b7500aa05fc12c8803100e1b2c54689fb185e313c11a8233130633ac5938bc50e460ecc45b8b2314461c5a596cb7f0f9204e44044b2789fe088c097848b163f05b436a4b0f96ba200c3a64b0b80d62d22550c0d715412c160538bb88ffb20cc385889d0ff92c062f78d9b11922efa282c50516fd0de61bc8b7e95fb157c50549b3854e0bcc111487f963a25e44d945158a2a21fa578c79f00492b5e2018f0c90eb36d443a4ad5931e25a24fdc197033a0ed243cc22d05e621e20fac9fb1a15005e1d38017098607d232ec3310cba2e7a38fc71f15660b020a7c14f0a212b3e6d4873c95971efc5638aac953b033c179876494fb2afc34d8aaa80fb01f42e447eb8fde209a396cb1b0fd5126630e84990e591d263a48bb8939b11dc04389cc94e7269c3a24a6f9d7618ca09ec62f18c104ee347813d027506162618184948329045bf4a4392fe35b2520cbfd027226ba51fc9970cdd18ce3598632942b313416049fb9bce36324f7cb7f060627ba1f7cb8314820fba4efcb7f060612744f749cd85ce181c1f846d7832e197c14286d7139308d41198722938f0bcc0678d509387) (q (ReplayFast.packedGroup 6 0xbcc076868f04ae023a038c053093a0fd404d80a70b620d0406780ed0d1e095c03840a389720cf2047c9111a4e13440bf4071963a2104047891106aa0c4a002c00514a6343202fca531082173c39886e50c9627dc08187d30faa232c2af80a2800b2dfc5ba807100be0bcc05f828b032e0c0c2d8807f108209b407283a308d2277449c868f0202134452f8a5d12e219b42b58005049e0f62080cb7f00e2017c03f8b7505e602fc07288410516065c02987cb039903965ba828b032e0bcc45d83030b62210458e81ff05ae03942688a5f14ba25c418984f713e20f6449e831503ea001401e862903ca055c03b40e5908222ec58e82d703fe0a2c0cb826d05e6124418185b113461194513893b082231bc347879f02da095c336830b13c61cfc035814b130a0e0c1bd83d9128607ac100855d03ca0a142c1803d01ca04020abc20f041631e2072c729062902fe24880e506560a9c1d180a10561017e02f88e100e22dd405f846907462dfc45d85b110820eb44ee815710822dfc02f8b7500e20e8c0f0849106061b9432587d30faa067414a855f04da24143b884f902da31ba02fc0bf084e3c646cd83290ba2389c0708665139636e46138f050c36206c0388ec716ea08445bf827704762ff44ef8d931d62170c67b8ebb0e8a3b3c7918f351fa6033402984911f523c642e2805f0c6218a430b85f91efa11144cc873908e60e2c22d8da912f60e641ce86fc817f01c40f7807116ea2dfc0298491019a27f411d8182800b27c4145819704da238434784290ad618c412780050d760b12038cb7516fe014c03882f3093a0a9c09683030b620dec1458197108209b4347825706fa02fc47081a709a213dc4f885370ad62e444f186310c522f7430683910726029c1ca41a7817e1cc40818b7f0b622dd4029807105e61274153812d0516065c136868f04ae247411c88410f96069c3d481d5022a278c4658ab90b3e321464184da817f2dd45bf85b100a601c4179849d054e04b4145819704da1a3c12b837d1efa277c48e8239084e3c1437a8dfd1b360ca432b87f51a2e174433289cb1d62202c52b8f3d1d8e3c6469489910bde029c70286f3184e33dc30d881b17c60d5c46f87cb07f630740d38237017d095e25a879280e321043d185c51d8e366c1948d170ba219944e58e271b72277c7588cf716fe0c0c02985b1093a0dec5ba8a5701c2309c79e8f8d04221bd46fe8fa91e3234a413b8b010b863aec20e8ecf06ca127402983030b622dd44208b1d12fe36940be89c500e227f427b89f10a6e19c4265853b1b4603b41cb829304ad0d9678284270e8a206c7918f35183a1aac4158357096a18843b583a7196604246d4838b179a18547c9851908de1f5c6b08d0b1bce36321abc5c51f523f4c1be837e800b27c4145819704da1a3c4f1856b000a1e7c68c42d7877a0d6c4e2817318dd0ac645d828b0b620ac4473856b13e205cc4f189af05ae0b02182c79f0acd07f61d583c082af13444b8815713e21f6c44282cd13b60b0429f833c83c30eb45ba88bb09220c0c2d88139096a0dd4310876b0f262ddc1608c4717ea14ec03587470ca60e1a0abca5f14ba055a02fc053092203344fe83a311760c0c2d88c6f1b2e05b40b989af0616239c413805f02aa13b4158836f09c607e40f04183963a0c0c2d8884112fe14040be89c503fa2bd40c1882685fb365c473428390b622420ffc987107d07be42081ef0dc907f6066849306562c7442089c502fa07f4338804503fd08e61458b1d1082286c4bf89c502fa19c4214888110c627c40f28ac900ae0bac6ce418392fe0334420826d01da0a5414882ad05661d9c3a68737030507fe0ff89f1058d082646389c083570e8c2498cd480ff01fc5298d0c828722240f2407f828601fc1bc8807159503f65bf85b101f901fe0a181ab00fe21043e58209032e1b92104cb750df211a41d189dd00aa09b434781cd09a20de40d3805b010e2dfc1ab85b10ad5073623483a313ba09b434781cd1592218c4ed8a6b00b60bec45a8087061619b401784dd03b507d649d84288357210403f8b7500aa050c3e586f9163a25fc4e2817d0ce21b940d589e316fe141422a893a83df1f540ce8841163a25fc4e2817d0e622dd44708647110a0a0c13683b916fe24ec2d8868f0f25050e03f88a30f96050c529870283ab210417e41039456040a0a1c07f028626540ea86cd06250756420807f0286264c4ca83d90f521b9440388aa828701fc398884116fe23843ed87cb06ca235446581430e6232320a1cb75110a16c413689390e3a29b45188a2b0d1a1b7455c8807155904865a08993132a0f645298841055a0a9c35487b316ae0824548407f80fe12745bf407f96ea01fc06580cf0d9501fe02a8b751bc201fc4c9899507b22474420880711be1ffc5548af906261f044ce886a80ff01fc2eb812080ff048452988410f962dfc24e8b75028635b43568b410f7a2ffc26985eb0a06131433984db00fe27a2090c121123a201c56541218286048422d8bfc834f218c564855d0b6a27c2090c121093a2dfa090c84116ea07bc0d38199032a236410181970242033c3e6412183de109c78c8f051a5231946cd83110cca2dd452b8d170bde34840d381971c4e36e417080551bc2170c35f861b10363cf46fe821104ee1bd40fa86331e463cd460e88210332) (ReplayFast.packedGroup 6 0x14259800e809b078c026404b817a0b0a007c05f010a283c0028939001e24244198b75148e11940fe8b7f0516012c2bf85a513e2283c0d884630606248c33684eb09e213bc5c485ba810b3024007c05f000a02140078b7e817715ec306847b021d021600280bb010a060c420805f02aa1cc439a873701a205543988b7500be001405d82f301822dfa068c0d1132615a2068c2f30b4a2dd415380ed16fe27c4096815a81830a9c07685a5097e12741b3812d01a2028406041ef93ba215446c81410145056e67685bd104d055604288c90306210447e40c18aee15ec2d28a17018205cc30b8b2f14f102de05b8a6a81a318a438240bb810a175c0c14085800a2dd4042805f03620344416828b04da25dc0c1884101762dfc47082f304de098c0968303066a12fc2d284f90afe285c6618b9902e60ea45cb40bb810a001402f81b101a2169449c8b75051609b4025857f05e60a9c05d8a1702e6090c5bf412d893a014c09640d183062d0411d8005010a24e402f81b116ea25dc025857f03fe21040aa88e1039a09743e58a530b9e07bc3d48ad901a2232c4c78b7f11262bc4236415580be0bcc0c182a716fe15841b34085810a00140c1805f04e206c45ba8977051609b442082f302aa23841378b7e82ab021402f8005036215fc49c827102b6060c1348b75051609b44bb804b10820bcc06e80bb0a4e03040bd82e505f618c446883ab0ade0552137c15b0b4a12fc4c183a90f1228440538827142e18c45ee4259897e1a22042c005030608ec12c805f010a012c49c81cd04bb21043e58a53052e173c0ea8ad9162e174a12cc18300be09a41798b7f0ac20d9a05dc32b01760d42121c46d01420d9a11dc0050afe07fc02f81b10cc60e8c5ba897708d20a2c4ee826d00b6021c19b882d0672330a11cc6b9070d07fe02f80050096060c4bf8b7f0de22ff20c1c183076e2dd4002805f1706197c17982a703fe172c2dc8607074e184c30f8233046a136c11c8133026a122c37580b705ba1ae45bf81b10b520cd42ba423994f20b745cd83ff080a2e9a0ffc183000a038c5bf418396ea001402f8b830cbe06c44bb857f0306017c002804b1706197c5bf8917065e0cd437886b907560f4a0c1c1ef0b720344119846d16fd017e0f0805f16ea1ebc5bf405f8fda017a0bfc391058d048631886211a4d017e02f80050ff5017e0ff812100be07fc0bf834b132a264c1ec883680bf017c596800482ff3ac471382111b3634a4188823904ee364c2e183290cca34846dc86f51bfa195c3fa85c10d7e3aec352841d03062dd452b8f3d00be3e340028f191efa17145f1823b1e0a109c5378f231a2e3cd460e8b2d1fa61b3c5e6838b05a6342c6f3817e8477001411c805f03fe21044bf8a1b185a2cb42804239901a0012100c2c705f6302a0f5c1730691048642088e10f9618d2038c0a117e9017e11c81ff168200140cd884116ea25dc090882d14a61f2c4a18c8315b201c437c805f04da07aa038c1ff000a066c4208b410472294c6a28b751906136c4bb8071040207fc3e584d30bfd0806100834483d711a440840718ac201c2090c1ff1082048447087cb0c69048611c800503fe02145ba819b12ee08ec22f81eb068a0484076423b800a07fc04282391682210452983451a8a080211cca4303fd08060028b75033625dc2bf81ff052e1f2c090860f09b61e9c10080cf19522dfa100c8410c1e1cec339826d13b613e404d89810632128a0f5c46903d620420ffc82f000a15bc5fe41fb8b0218120fac83311c222120f5c60f052d02ee5118ae2800b00145bf80bb16ea2e0c15c86210b62232441983b700a60e9205dcb7f017604f405d81eb000a2e0c31385cb09a234320f7c28b074e181c26d89e283d702ec5bf8b750f5e07863e586e6839b28ac50c8a0c83670e5c44540eb893e1244075413b94921a0a05dc0bb11c220cc398888716fe00145c1813b0c4212d43f7895f0b62095c18183a7141e181c12c8b7503c20a5413689db155e13e424f8980827704ec002893917061f2c56f84bb0c42172a0d3c4df09b211720c2c491063e11820c1cf191036109a0bfc431108504ee05d88330f450406010801f00322dd406681b281772dfc0028b83093a0404179860902fe0a9c2d8828f0c4212740298b59032e095c4af813b0d1e02ec14686d903c904ee2d8849d0276095a0bfc17f16fe1274029810105e6264405082a716b21824002818516ea0a2c4bd8182830b00145c1817f16fe1274029810105e6264405082a716b21824324825d16ea060e5c18607074e065c099813509b622043d381e50b0e00bc48c890e82ff2dfc080849d0c12014c1798991014e2dd41aa8197106624e43e58d0d11be26ac5de864111a62b2436483770f4d0406080893902af22c45de86ca82032dfc0028b830c4231bc0fd8b7f000a2e0c3108c6f02da257c24e8b7510661f2c1e28b550d950396267815c817f161c59740838b1e020c0bd408f814e2aea002c00514a63432002cb7f027a001203fc8bb030a05c44528aa080e303341214005800a0ae400283b716fe014c00288c907de12745ba83f5013601c42d887bf00fe21044e3891d01da1a3c04783030b62102c29b84d10231023e56381190c86134452f826f04061524474855e80e323241f78b75163a127402983030b6221041fa809b00e2))) (q (q (ReplayFast.packedGroup 6 0x2d2c0928129055a029c0368ad105d61e6c068411796fe2e0c3038117023224e4091800f10c62b243e58964822f045c00e82e508a1045e49c8053001e0014245811702ae029c179863a824724e4007819702ad0456172814e801f0464002800f0e62048c26884b3096a301425c84b71706262c420873f0636056c58b863102ee2dfc2d8852f127227d442582f914da22ec0bc8195058e2204138816309b210bc0ce856d03aa045415e858882472dfc390812282f32ddc243807c8247003c08c8b7f127200140bc898b14da16c4398815b02461a320bcc11900be2e0c53d860716fe24e4002800f0e6220cc470871303ea1f6c0e382f302f20e9c45b87751446129c450819300fa276a0e3c1e1001d05e65c188bb0cc20c020adc841168623843898aef036a224452e8a5f10c221740ad87d51159048e39881f50fb609b203ec08900fa2c0a007c005001e134425a8b8313162bba007c119127205e400780051316091406782f30a1a071c0bc811916fe091406680051272048a0e3c257001e2104002819d153a2d0c0e3425784da0a54672424596fe05e437f800f19ce0a5424e81310f9619a20bccb7f1272003c4208005131605e406782f30a1a09142d88256848b1c945a181c682f324e40078005131605e423d84711726270c22187370e6a28a4516831315de0014007898b00be210445f8b7f00a616c4148812f15162d645d3829f0566029c1228b43174625645dc8535162e263c176899a85231f2c37641c7800a2dfc007884113161d0c42e87af13a22ee20bccb7f001e2104002898b00be071c02f860714f6178c35385870b1a007c5bf805f001e00144c5884104ba18c44688b91032605e402986230c3a0ae45978223091e0a7c4cd41c78526097431888d1038e0a42149c01f0ac50a4602985b11082001412e8b910c62008c65581390f96297452f85490d51071e2f18bc3038e07241a886e90d1e021c285866e83f3007c010810117c9003e419811916fe001400789391706048c5bf85b104ae2e0a09cc881129e0b1a091c6ff07360e5c098820d00a616c4303869d074e04e424e83030522033c3ab88b705ba288c5cd85b7081207e40914291826232e4092829105260acc4cd89ec84af095c310876b093a0c0c244809b0d1d0d264b489270a822a0a079c5b104ae1274195868e801f2dfc2d8805f170611a41d78375019a125c158800f01e60ae40988b610f960d4a15cca7b0c0e09740bd82c70c6218442c38193165e22845828ba682330ae445182b90bae2dfc3f682f3054e04b43f682a705e603b408c800516fe1fb402982a709660d2412e4119857221043df8ac702320f1c3218a5f0a92201446b42b9876e2e0c1d3883311920ae415682a70f7e1d3215cc2b917060d5432f87ec86ab00145bf8053057217f41a4c49d081e0fd2108c21115790cf617083cc85730edc15c87bf158e24e45bf80530b6a2e0c4648833067903c610880f086831a3c1bd853302da0b1c696848c867b18841d24339908a0ce219bc24b105630741888d13079a3e8419b433986223e8421683378d820c2a18fcf3108b10c7639c88308633195c3fa400b80161fd218ac00b0fe50c467e9885286173f4c3f143099faa214a17fcfd50fcd0b867ea87e2856f282415b8a0a85af022c37d404d8a5201320c5c18b0aad0b563208914807f00fc5c1420990660822169c8390e590ac6329849883230b845bd40138026146a0c7c191031d06260c581888177193405d41fb8c8a07ea0f0c1e116f506e619a81b8852f161c2a9428f90f62dea0f1c2770c6d00c618e81e2804b067c012400d801a00c2142ca7316fd09de2e885ee832b22ec01a819504da1f2c37c419588d21f440ca86f9090509c626888e7111e0ec4595426f893e1c22134c40f04b901160988045044509762d887ea834f0b940d3414f829e1232079c0cd025e02245d3807513d503c61848db681a7034c45d83af08d205c43038bf701ae26bc16a82dd01e201ec1f8888101e5003e11d88bb001e1c7a121c5470b621f640b689d8801f033400740998c36207202fc09916fe22ec00285711066017c5248a4b0a9200543e588df0d962b14512405f80be24e4569400f899e003a11dc4cd05fd07fe2c7835c83e7366c2e841b18f061f4c3ea859482b71ca4312405f8132017c5bf415597062d0c6144099800a068404c8967127215c43e584d11492292c6278549100a200456d8ae1116e27ec1da8a1914460a2c17980c102ee188c1a88b64818320cc56a40999812001406080990e6227d43c28b83131226340c184a881332dfc060817700a60abc04c84c703062b9c36a815b0d95026606082af16fe014c0bb85a5000a2e0c4208b1b131615e436a8099093a0fd2060c7cb01821cd439b88df106606840028abf12721e0434d8bf916da32544728ab510022b844b4881702aa263a060cb7f00a606a40028afb098e237c41988850d960bcc1538939018222dc19783b319d6288c5918351163e1a9a0c1c65f10f103e62d488b71426033c24f88a90e4603e20adc731019e2092090c05302721274090880907fa028461241559432284a07cc49f01f1034639b8b6d1475030632f8a24817b28bc398870f186e1fc2042c731145e1f4c55387d516da282202fc0050cba15c2007c5b1092e2b9c17f8177156607cc3378bd8800b) (ReplayFast.packedGroup 6 0x1240748106809f17e402784d111ce1d5418d82cd010e139c4c986d3034d03a6031836c809f16c44f8804e80a7058c4a586a080472dfc0028b831072000c5bd80e91686048c01184d114ba297c027893913160344069404f8606013c029836300922e62029c3ad117611a42d8800316f60a2c0cb836d00a6083401a83970736018c6008087058205cc0b08533040e2e2429e858d0b31014e34782c7172214cc0a588d102e60eac50a40238b62006c0118053032e04e41534123800a038a090ca8911b10476536808713c1017e78c842700bd04665c18b430b2a0c6a08bc4dd102102de58e88391682268a026c005075611dc173804d064215f408a80b6809b00145c18a53009a0b3c0e2855e822b0e3468340b79706294c41c8b410bf2320c05b400d811200145c1883900062dec006847711da27744e281eb11b103562d882a701a9034e2d889f100062dec08780cb054e19c4069840b06cd043e065848b0f1503ce7d48338809f16c44f88303092211a407980410a0a1a3c163805b009e028c172808705e9038e5c18b4301c503e617d8b9881e70e8c4ee40e381c62e0a004cb3b001103b656387190d41038e4c5831a809b00145c1800316f62dfc026808711da20e454840d79706262c52988fa81ab0c0c27b89f101961274096805301da32a41bd8201058e0d041c986290c1a2cba069c005170620e40018b7b019604b4076836704d203b410182c681a3291462e405f9036017a063cc0f1705031618583cc817b056422740b986c612c204fc603021d025606a83351831024e4788a31118502160f18ce080ff3ea4360407d957a1a1203ac8dd11e22e3a022c72f10e100566438312800b19dc001c0050006055400a800316fe15fc0028045145e25d427985a9033612f42ba865d122e02f4042883d0dc9017e5f18336808b0054001800500ea011402f807d16fe066c071897702e2014c1578975143624e407c407d802a001403a80450cba2dfa02fc01500be001403a8045097a000c4ba883300fa01fc0cd857f10c62dfc2d4805312720c9c0218dcf0a92322424f8a29145a033c5de879b191e2b640b2809309160d4c46588a70181024e407814d023a141a03fc0e316fd01f603a8005008a005432e8b7e80eb01d400a857f0336218c0018005106630445bf80150006048203ac0150006038c5bf4015800600142918005000625d400a8b7f00ea01f454580cf1b9d01f603a8b7f00a60014001807d00ea0014001897500fe033c6e7407f800600146088b7f002a00640794075802a2dfc0668497065500560028003182200543d78b7e802b0014001801516fe014c03a807d96961e54419897512720c9c0218dcf07b2127c5148a2d019e2ef42a4896515b21e6c561898f0e92030203ac01516fe00145a580030f2a20cc49c832707b225945618ab900ea28a451689ff131e1aa446a8ba916521b6c5c780a70ed22cd45388a75155101d649c8003000a1e5419383d912ca2ae45618b4b106625d46b287370a9218fc16a879b15ba01fc156807d00e901fe0018a1b092e03340298833000a2ea409280a7026e2ee444c834f05d2263a03ec85912d10056002800312ea05f400a82af02ee188c5bf85b104762fcc5738827013e19bc05c4015800600144ba817d10662dfc02985b1002a010c6e7849f019e01f40988125174e0ab405389cf17ba1a7203ec005002a000c4ba8dcf019e03cc5bf401596fe16c400180050f2a20cc4ba817d06ea033400a88bb092e0ac403f829f00fa2fec04a801b003a00d437f81310736024c5d38b2112b2266c2fb8b0b13b102565bf80cd01e501fe2d882b1092e014c1ba8ba9024a029c0988133026a090c318861113362ee46388587114215142ec407d8e6e1f54354407b8b1e0b8a03ac2ad054e1d32007c0cd037d000e00184b3001e000c2688d0c8007003c002804500f62dfc00280750006060c32e8785131a262447986e680f7001403a8a2f0e62003c0228607074e01fc04a807b00fe001408c8b7f001e01141d3800308d2034c03e4095884a260203dc003000a003c022807f00ea1cc451783a70c0e03140cc81710c0e11a403d82dd114a035c04a866e818b10944c0407f80be0464002800f008a181c03a8939074e045403f8785131a26241ec89651592031403a819703c10316431852703c101fe002800f008a2dfc03f800281270b1c02481b280eb000c3d78b7e808b2e0c420869e8007003c0028127012604645bf805f0afe24e40d4800f000620cc002898b1a3a0d142698ba103f601140918b93065e006414980c70eae01d40b085f10539024e007800314a63432001c11916fe017c5c181170afe06a400180458c0e008408a88ef0901000e5c1805f02322dfc08b819b0afe24e4002800f1696014c3fe81fb12ee181c419848b008a1cdc39a80cf177a000c00c829301a2066c2bf893900320a4c2388089094a2f6c4c48b6d05aa0b3c0b286930b0a10bc284809318e20f5c0c080c481a304a4068809307660f24467404582322e0c5bf81170cba24e400281fb0c0e22dc511812300320a4c06383a700e9000e0078005169620cc08c82c71102000c01a8b5f05aa262448f80450eb60b2203ac0890afe066c029807b0b920b7403a843d08721a240b0842f18e2129415983f48247066c4bb857f0a4e1b2a068cbbd019e)) (q (ReplayFast.packedGroup 6 0x3b625080ec82072e0c41c8b1b0f0221da07ec9390b421db453140fb8752100207cc467051a0afa042c5150e2a35646cd808481ef2c6c0d88d3081d71c2c44e8bb881d32d2c3ce88df1181035678c842707b5034e63a87cf14cd03463ee8bec816f109c186405180a20792051c2c510921e5c4b4405580aa204a04bc5b318da26da04ac5b30cea1a644734093859a054203ac6410e0501ce25f823880db213c1ee405f855a1fe202dc7cb15722b6c1e34053827e08f2027cac10f6e2ac2026c59d0f85012607c82c680472e0c4c985c6803b2e0c4c58cc6801b2e0c5a1801c800b2dfc00680051706008c529813c8047000c5bd80cb16fe24e40018b7b001a0a841458197000a2e0c2a68229045604f40118049132a264c5d7404996fe000c5bd8005001a0a2c0cb82a10a9a287c09e4023897e307a010c30f0d8d00764bc8742801b00145c1800d1682294c41c800316f60a2c05b8755063632143078993127200740108089084a27740a28b9b05d60b74011804901ee1354167816104ce076c564818709890126002800d16fe2e0c52980b7003a00840448839168232143aa860f084a05145cd82eb0046277423d847100062dec26d801f021e035c58b81970b620c0c02784b3009a082c10780491352196463886171b42062a026c09312722dec14581e512c21e74475804c809f00140068b8314a62d0449c831b132626545d7404d869e224a024c2a90b3207a429c4023958e059c01f4021800a2e0c0068a53016e24e441c8b41190a1d5430784db00062dec1458197004200145c1800d1272165a010c9e3135a218a00ecb7f000a2e0c0068a53016e24e45a0831b1326265441c8c850eaa183c26d800316f60a2c0cb803b08ee23b40a18087009a1b4c26082cb007d00365bf8005001a30445c1883900062dec00e8c6f02da14042688a5d14be19c40878647148a24c461b80eb191a0b2c0018b7b18de05b426883030cda00145c18a5f02e616c41ad85df196610a435e8a1b06da03f41cf877c803b00140068b83107218c4693400d80062dec5bf801d003e00840878019060616c41458005170624e402484d1148e297452f84f7148a008c314800d1f5215fc05d804f0756157c4ee82cb08e2150c6388bbb00de025c039892502c22cdc14c82c2809f000c5bd8b7f003a007c0448939000a2e0c0248a5f0042043c52e8a45004600347d480bb0c5216c41458a6d151207bc0654023803e000c5bd8021021e10941818005170631bc0b98023075627745318542801b000c5bd8b7f003a007c010810f000a2e0c0248a5d0032022402d8a5f148a24e4068800d075627742a1849f19d10036318801d0032007c044805b16fe000c5bd8021021e00145c1804914ba297c5228103127203445238f7d09a23cf42e28ec71e0a3e3441c86f51bfa38a44e2800d162a2c5c758859d1bce0c6419285c1139636e46138cf70c36017c1268823046e01d448d404996fe007400f893900062dec010810f000a2e0c02484bf009e2dfc18185b1009212cc27b800316f602ec2bf801d0032007c044805b127200840878425000a2e0c41c828b032e18c4314890508ca22d46a28995132623b45cd814513ba0bac2388c7100a60bac259857f1272000c5bd828b032e00145c18ac702ce36742af81e709fa13b43cc40539716079421780a3173a00bc6ce8165124a1e7c54d8759012e2eec2f9404f98de05cc0118c1f012e0d32024c005003a007c0718b7f1272000c5bd8021021e0c0c2d88b831072065c02484f704ea013c5bf801f011224e43508ac300062dec010810f11d600145c18275084a20e414581970c6218a448288b51a8a207c4ca8993173605144ee8dbd05d611ec238880118e2224c0f2834f12c1013e637866d02e607b40118b8b09c20eac036834c809324e4212800316f60a2c0cb8005170612dc25c84d500460eac4ca899313ba1b4c23d84710092185c31488b518e22e6c26c84df085d01263bd841510d200bc4734023811229b409089dc803b2dfc18185b1000a2e0c41c800316f60a2c0118939009e18c4637816d003a134452e8a5f15f2097421480d3009229b45228aff06f62fd407d80a705ae0c4c3da401d96fe013c49c80530c6231bc0b68173060600145c1883900062dec1458197003a19c45cc84b307220254259842106060eac4ca89930bf6289c369860b0c1a135c26e849b0d69025645f84db11b200bc13a81ed03c9014e5bf804f0c6231bc0b681730f3e008c1818005170620e40018b7b0516065c16389db006a13f40018b7b021e24e41458005170609d43da84bf012a24942af84d511b20472027c0050bf2008c5bf83030b622e0c41c800316f60a2c0cb805309a2297452f89f109ee013c00e867117222e64314860d11a20e441d589950abe31c406a87b5137e23d2027cb7f0b62014c26889f1009e000c5bd828b032e00145c189db058e043c01a80e90afe02545c48161124a1ed463340e99706297c52e8a4502060c1c49c883911d6207c0ba880115b6091a029cb7f127200145c1883900062dec14581970636320c4ca89930bf62204074801b02da25ac02940e993b6043c3da8254809f2dfc0028b831072000c5bd828b032e036423488bb01ce0e8c49c804f074612441d688bb08d20c0c2d88631144e31bc210817302da0b041638087006a) (ReplayFast.packedGroup 6 0xe84328406b800e0bcc002806f0606001c17988330f9624e43c081a100d60c0c1d3862100e501ae5c185f900460d2c5238b1b0c6207ec24a83ab192a0b2c46a828b0b3e2864571865100d62a041d0406f941e01bc179813f093901be11d84b30b460c0c41988df0f9624e41db87310f5207540e6821111f20a542bf8bd30bca13e403784f912720844398849f161a283460a8a2314d617244ee860f17ce021c413868f009204342a5835f175901be0698631103e03f408f80890f961ea414a883314ba297c03783ab138a29b44338155067e13d2037c731083227740378a2310d2026c57e411f8a96325437040fd8c6212cc4198a1716321e7c1278a9f08820c4a069c4f90606209c209820901f9026e01e8a60800f283c41c80d3093a032c18180070f3a2d04145818102461b1c31087d117ea053427d400781a617141818a0f10723df424e8eb1000a36b437a8dfd001638a42e084271e323cf47c681fd000e34a434b81db126e36e4358811f013618c46938f050ea62f8c0628c1d028a29bc6708de71265026e0028eb11bfa1bd471480d31efa283c41c85c51f1a07f424e8303000e34a46d681db0d2e24dc6dc811f0516002c2e086b11272109c78c8f3d17ea026c05081b909a212dc4738275135a14045d8802f1d8e3c140898cf70ea604245f1824d024106e60698a0f107202ba0c0c49d1682294c6a28ce9051624e44d680cb096612fc5e981a9037104860f480c4815f12741818bf501360a2c0658ceb0d1e276429b8b390b5a166c0578181172214440b583cf07920482057c59b0b5a0a2c181849d0ca2336c66a8423083e163405680af0dee050c59782c28303182c30683cb07a20d1a08fc49d01a6283c181883901960e9c31081810f92194414583a10c0e12d431083a7019619fc2a081630b0e163459c850b02860fca003cf8d0b8a3df47148eb1000a001c06583a70c4212d45fa8111023e0a2c4348cb909f6072466d4007800e366c49c82111e0a36b437a8dfd001617042138f191e7a01340f389371b721ac43a98be3018a30740a28de70409001e475883912721ed418387b7158e05d413a825b15b62b8452f8a2b0e82157c4c786dd1032001a0fec0d30476032c24e80d3097e12cc49c828b17a606a42bf821303730e84675820a827f168c25f84b3074e188443e865f0ed6209c0dc823881a712743c08a0f027a20e45238b1b01a60c0c0fe85a308ca0c8c5fa841b0142108c20f807310ee0b2c035823515022abc4d280470ade15cc09f838105020e6c4d040738b461274065865f095e131c3b58aaf037201ca069c78101a5049e41c8adf14a62d0410785ab15220c6c093885f13261dfc60d42439a521a5c6d688af023901ae2688c2b08ca01ac06e42138112084a08ec11d150e35e211ec4b3093a0c0c2d18a8102ae2fd211dc4b317a612fc2bf80bb093a06a4065828b19d60e8407d8925198605841a88b4d0b0a11c44da4213825e33a423e876c83ef1eb452b41f198620534111418b9b1a062c4148d291432103205cc10b093a103c30b8b2f14ee2e3405c8c3083df084c0fb81f111d607ba11ac5a30dc508ce475847480bf27f402f8b4c845709e43688249062d08a633c81a6826f2e0c4c58136842325fc6cf420f91d62ba2106cb8312fe0a22105c0fb198508265118a94840f11dc5c18089084a0fa41fb8742840b29bc67085d1126500fe01f87b715be1dfa093c7c70f9e049a101c09b08d508064c788db15d107ee5c18c9310ed07e668581a683eb1a8c18a41e783ce1a8a0edc1db0d4504e63ee80b7027106c64158c1d036107b65f18c1d018907166c381b28363344c0d881c505c20f320e3ca53132626545018bae82cf059c5c141a78d862b5a0cec4c3077e0b6a062cd13063a0312068c233046a113a062c1a7038a031203fcc1d01a2344c4eb8f9f108a01fc0ce41b3959e360c0f680b7038d066e213819a833b06cc0ce83cc83df00cc1648791112d07b62138098838f2f8c60e81c683d7377c42281b1079a0b842e281c4838f344c18e81c7038a0cf20f4c1451839025e56f809683cf1674108804c83b71a5c632887480ff3e8c03f41c79f420bfa0e2cfa100fd06fe75e86b283673ea46c541b19f520c220d3cfa9062106767d487e083371c1c40e419984ee34820cbc4030e7906566d48f0e82ab238c5ba4055855a081402a40f180f60552042c0f1010903a641980e8803300640fc419390920b520c0c655030103d632f80f4831f0064149418b90861eb207cc64f01f106261148db2801328cc004418784122dea0c1c425031d03c6078878e83030aac0c4417d95c214aa07ac4c701e905e63e4802b089d05de3628427063d05ce23c81fe82e30fe40ff416d91662e0a006cb83163a20e4006413797062d0c41c813682cf261c42340f181e2013207ac32101e905962c7867e82b7379c35b41578136209a030cbb100590146030805082ab05ec3478ac912b614420a7c09b091105360538c38829715fc2598a8e80d701ac5fa413f866a04fc39141459e32109c1254143855a0a6c0858566827f024461e413d948e259a09bcb83026e1d4209cc42713750276317809d084a330469a8c14826f31443a1412d97060c4c07140539a5224ac02941278b5e2e0a091cb8316e22d043638a530f8e157c18d411d84ee3812087c36b0091)))) (q (q (ReplayFast.packedGroup 6 0x145bf803f036d022e093883911d612cc181808914be2a7c189855f161a214424f808b12c60fa42c889c504e502660ac8b07051600ec0d284d502c60262044c4a1107211dc43b8a6502060fa4044855a8137001c23b8a0f131620e451a8137003a183c26880cb051600ec2c780bb01fd02660ef8321019203fa03fc47f0b16192404f402f805e338200bc58f00760a2c0ac860705ce11dc1d38017139a2ec429481e5022605c203cc52902e501ce0b2847880b300ac0684045896a19ec303402f94ae078a00ccf3d01320c345f181b0802334a452b8638801302d43ae40078032001c5078009008a0a2c00c8007141e0024179898b002212cc49c8b9319d6063c017404580b61f2c4c5884102da00740da8a5d14be2c5c2a4871d11aa12b2017c13700f22f4c5c840198012001c5078019149e262c59f87cb0866134c42086af0cce21745344019800e283c00489f505e6262c1458607096a24e400c88b9054608c409e8a7b020a144416e82d9005e21a42458bf316fd00660228b7f000e283c0048939003205f402d80f71686237c14582f319d612d4303884113160b2c39b82b7116e2e4c510818f0bc603044c7868f17861e7c5dc89d90a16009405385e719e901160038a0f00122d0c46f8841008a074439a871116220a0c1784045941e001c49c8009003203dc53d817d00b62d0c46f828b05e633ac25a86071082262c18986a1135a2e9456180bb0cfe2c544348be5095a00bc514889901822ee4051879f014e000401286b919e9006614582f319d624e425a8607131600442bf8b9305a6178a00ac84111fe00440694009800e002406b8009002a026c00a8939141e002452986a115860a2c09e8607135a03bc56f8007131614ac5348b15019601146758019126a2fa2022c83914520804256401580e62dfa004ce29000e283c4c58059021a283c41c8007141e016403f811f1272262c3bb8acd0e5600543508b7f12922ae45108a19019e29b40048a2f008a188c11684b505162d0c4758713131e225c3cf879713b2328467f800116e608ac2d68649169d04360868acd145e0114395812c821b2dfc002828b019633ac7588007141e3e3409e85c5021a0a8c572898b10722d0c07188d109a22e440bd8bb70b0e1634315861904a104366d6898b009a07d42e086a3027a3df479e8dfd126e1bd441c8b4302fa304407180c71b7205b40758f0514ba297c58b86b11942345c69488af14ae0474670892f14de04bc0868120825f3b1c4f2410d8336360c08641218d1625b446d85f4823f04f430384b514f60a2c49c898b01960a8c11883f305ba1444082c54119d603f4137868e80ff016449c8007141e262c41c817d00fe2b343bb88eb0e5628645108369002a263c55c86a080ff2dfc76380cb141e20e40038b4301d6016409e8607096a0a2c49c8ceb00fe3c1450d8c8d16b6297452f811f0196181c25a828b0112063c097810508f611c41f38511136a13ec0e081c90a11047e5f4868f02f603c416f85111592089417582b510fd01fe507800500b204f471481211d621bd46fe8a571a2e090c67089e51b5a22bc02686a3126e36e467b81f50b821ac42e28f7d1f1a3cf4537819b027e283c0028059027a3df479e8e291b5a001c4c58939009a1a8c49b8db91d6233dc0fa85c10d62066c5f1828b019633ac68b8a5710722d0c075817d0dea37f430384b50b8a3e3413a8307158e297452f811f0f1a05ec6c18587039616340ec80b700fe13ec4348d6105562cbc68582ef1bce062a09fcbe31b361bd40028dfd14ae090c6708d291b5a18e411480b700fe379c21a41218516032c6758607096a29ec6df89010d4e122c23d847110d2073c0e981bd0a1e26d427d411f811204bc082847d03b2075c5d98d9c82372edc413410d816e07b207ecceb17c9016602c81b716fd02ee098812f02f501665078007131602ec5668a2f008a033c3958059025902ee2bf828b000e05f450782d3127202ec4c58b431072234425980cb00b2038c0638a97162e33ac2f1817b144611c4097886916fe00f46ce895d05d60d3c2888bb9136a155202cc05916fd00ce5bf815f02a608dc34580330691026e56f8913051624e430380cb054608c413f84fb07e6195432487d10ada0b74288821d02c6070c4348551091501ce065805880d701346d68b250239016632f814b13921e92003cb7f0f422dfc49c80070f96016456f806b000e1f2c02c8c751066283c0c0406b949e048c22586210b95016675880051b5a1bd46fe800b000e345c0f3804d126e202c179883311be109c78c8f3d1f1a0c0c03580591efa283c2e28a57093a01cc04d8d2904861bcc35880d31b3603f426885011d8e3c1467b875317c6031460e814514de09342ed81af02a6144a07ec00705e60014758830300d601647be8a0f106636b437a8dfd0016345c0f3804d126e202c52b849d00e6026c12186f30d6234a42e28f8d084e3c6479e80af0c62349c782875317c6031460e814514de176c6f381f681a723fc13a87350e6e0c4a04dc05b1066237c3e589390e621ea40ea81cd052a232c2cf8ceb103e1b844c786dd09ca224c5dc89951326080c2688a5f0f3e1d2c27a868f141a14cc4a885b3155901ce4198621096a02ba02cc2f310661f2c49c87811a62313c09d811b170616cc2a483a70c421dac02c829500df) (q (ReplayFast.packedGroup 6 0x50a01dc01516fe00ea01fc30305161b4413e828701220aac015400b96fe005400589430441002e5c1803f009a01dc0058b7f0f9620e446f830307560054248828b01b225fc234822106660cb452a892d13ba016400a8b7f0f9603e446f8839140a23fc462899513260c0c248828b01b201a4167819f02c223d401e886903ca077408880c30b0e2aec3148dcc80d32dfc00a8221065a0ccc23487cb1072237c181828b01b226bc2418087007a015427a8d5510ca21642a5808f04bd0166675868f00b203e423483030922036404380a101ba365c07d8af304c605a431480df06e21a541b1829680b326bc4738cc315920d0c42b856b08420c12015c9b100ce2e32005ce29170601dc1d5801516fe124414580d912fe264c4ca830f08d2088423186c706660cb418189dd01f201a45c18077009a00544bf8b7f132600144ca830f044224b47be8dad007e1bd46fe800b01b2061475885c108c61b1c2138f051e3200ac5c180770756013400a897f08d22dfc4c98005132a0c3c110892d13ba021c2e4842104323df46d6803f0dea37f400580d9030a3ac42e084630d8e109c7828f1910720a2c475805504ea3b1c6cd8329157a1a8c4e58db90d6233dc3a980790c6224a43458de7049a24cc0a28ce1088a279402c407980ee0eac026801516fe0c0c6cb402b9a52295c34b81db1bce272c4998db919c21ac45378753028a111401581a71a16345c3d64069935e239c5d886d104fa02444d88067050e0aac0344077809a01dc5bf801506960c0c1a287cb1706124441c828b01b211a41d18221075a0ccc0098ce919d626bc4738cc3015e2b243188343035a2344439885680ef2e0c00a8b7f009a124441c828b01b211a41d1822108c60ccc196812301f20c0c674801317621b444d788e704fa0a1c04882ab1362019c034c10b171a25cc1cb839106c2215a009c30308c602a407c83a30922037407d8d97084618c431488d10676004c05f80ba80cf166c29d856a80b3360c015405594ba297c0aa88f4809b2e0c41c8b7f002a262c51a816d00aa2bbc52e8a5f01ce013202ac01507462e0c01f801501b22dfc4c58839146a038c52e8a5f1636035c073804518220eb426880f908d2183c145890b10e62774181805516fe035c1818b83002a262c41c8a350c1e3044234887301c6134407c80870b92004c2038423083e122c09986f7156d01565d889af0da209f4143808d01220aac02a87b70892161c67580b90549015606b83031706038c2688839146a2c6c3078ceb0bc6215c5648342809b1f2c58b805b02fa152446a84ad0b7d004e2348012808b05f458b883911d629141b4884b131e218456d8ab916a2054201fcb7f00760052015c0d508c600aa012c83911360b7c00a80d90bea00945a182ad1772125c6f6403b81020882015cf8d1efa1714015403791be152446b402b9a2603ca012cb4310721c4c0f740179e0a360c09c4015800e11dc5bf803b05160094507801711be0052012c1590b1e0bcc4cf84850a521c6c06d81fe804311dc01d8a590b1e12144348c7319d6239c66180bb07a22bda00bc025141e005c4bf8d6c802f001c507802500422a8c00b8b7e804b001c23b80cb16fe00845078007007e2b2401b87c90c420c0c24e828b0056220c012802116fe00dc3e48007005600fc56080bc804b05e40ce8059017a00940cf816115d603941f987b70fca1e7c31e85d500aa153c28b837a806f001c01d828b01962dfc0108a0f006e0b4c507403780fe12d401b80ff00ee04cc09a807b0baa173430085dd04f21bdc155882716420e2414b403f9272001c0108a0f007e1a84523807f09a2032c5bf828b0076163c01b807701fe01ec09981350b9a180437b8827008900fe5bf802101ea001a010c04d02460134003828b16fe00840658d29013638a4507800500ce01a452384d1007d01a65078005000e38a404d80211a522dfc026806712fe2c745894067871e36b40ed869714ae3c640338f3d1e0a109c3d08de7027a37f44e589331efa1bd46dc8ce10d7e1d4c5f18089183a051412681bf087e342a026c00716fe026c507804d14a62b7c0d2832100760a2c065847703fe29645b480b308f100c65f1824b0061013e044804f148e3df2026c3210afa0b9c08a823d0966168c31888390bf2081c3478a170b0a0bdc05582c6807f31cc67583ed01050086507802112fe326a018cc1d0111008601f8b7f141e001c23b828b007604f401084d10062059403c8a0f0042294c2e28a5d14be29147c6803f000a2dfc09e8f7d127236b4003809b1bce0f0c2138f05071e3c6471480671e7a05d476385b3009a205420b87531b722f8c0628c1d028a0a140348303013a0624045407982b213544cf848500f1008601f8a0f000a2dfc09e8f7d127236b4003809b1bce0f0c21384771e0a0e3c78c8e2900ce3cf413a86a11d8e366c0ac895712a620541948a610eee1db43a989951326157c4ee8be30042370c6498f8d0b6617140628c1d028a022c6fe89cb0dea23ac3cb8db907aa0a14129807c81170c0c01d84771a1218bc0b78078809f022c49f894119263e342e28303018a3df458d804f128a119464c809681171edc61988f715be3df4044cf8d0b8a031201fc0070afa2dfc23b84bf0132001c5bf8a0f0f6a00fc5528088807f00145bf800708ee1ed41908a0f0116) (ReplayFast.packedGroup 6 0x7d40ed801d16fe1e844e58dfd002a1bd40098d9b04f600dc2d98f19001619845c18663127202a47be84271e0a24040b2867f1af23ac456486f30022202c55686bf14de1f2c3a981451c5211140448de7008a0352012c59b074611a44ee80d9058e0124408839106d6182c012404d8a3a0bf2022cd8d03f1002601b801d16fe00540058469075a004c145865b0c9e002401a804b033e068c241400996fe00dc2cd85b3003a00541d184690016124449c89dd00260a2c181865b0c9e1a3c02284d10a3a14842b689ad149a372427c818302c60022022c015001619845c1866308d22dfc24883a3127202a44ee868f006e16cc1d6801305160c0c41c804d002a2dfc009800b0cc22e0c3318469074624e405489dd006e00b441c85b3075a0a2c06c81630cfe2b240a88aad059a1c343e8804513b218c45dc88a10eba074c36f8850809b2e4457984f90092183c0438a2706d60d843a18bb114fe013c4ca83e08097124402881e5043e086c0328c470962185c37b4029806a11a414580d9135a1c043e8805100ba00a40838161010e2332022c0ad02d6374c0f2403780960054005866117062dfc234803709a220e400e804d002a2dfc009800b0cc22e0c331846909220e8c49c80a9006e13444d686a1003a2774145816312de32fc02280a0809b204427c88b5188d01160b1828b0cb6193c06c876104d6252c10a82171b9900de00e8015074611a400586611706198c5bf8491127202a44ee83ad00260a2c181865b0c9e036441c8061002a2dfc005849106060a2c06c803708b600d4673804d10d100de00a8b7f001619845c1866308d20e8c49c80a913ba00dc4758839008a18c4181801d075a0a2c06c868f0ad61e7c1198ad1014e316421084f910ae19fc4d6831305960b04043805480c3371403080470262088c1fe826504c20b0402787630b0e1e7c0a140619b8a0e8c23489dd060613dc1d6828b09220364347856b0f3e018457984f9010e159c5d882c1055a237c048854c80c31e7c181867f02d6161c59781431611013601c8384809700540058b7f09220c0c22d8040808b00545bf8013001619845c1846909220e8c4ee8037003a0a2c181865b0c9e2adc29b8a4d1206209c29d81410216087c4508035009a0b0a00ec015074611a400586611706198c5bf8491127202a44ee83ad0cb6193c06c801d0b36011400e85b3002a002c33086631272134422587cf0f8e0462022c02d0096007400a83a308d2002c330866316fe27740168044809720e46e2804b0262011c111862d02520ff41328261014e0b04500851e8097012c30b8407081e14942e48695010e099413087630581012e5c185b30d1e2764025860f1471012e5c8817b02d62b2404982c0805b0eb418180d90c5e342416c853106e62ec453f802d021d007600a800b0cc2012c268801c80970054005866117062dfc331846909220e8c49c80a900962d0c0098dc513ba0eb414583030cb6193c06c84f700da101c20785c9010e2ec4160804f0b0e2cbc34a812904c20a6c023815d057605fc024404f8582058402e8cc28097005400586610cc62dfc49c8013009e13444d6804b0089013e00a83a308d2002c3308b8316fe2774145865b0c9e036401b8b4313e61e7c2b5814119721a3a025c3ad08d20a2c18180d90c5e342416c816f06e62ec44b7802d022d00de1d680d90c5e062468482d9023626bc0304013802a002c33187b7158e004c2d985588027002c00a86610cc6004c0348b7f060613445c184910f6e2b1c58e8839001a115c22d897f0ab201044e28dbb0ce9004e00280150016198c3308b8316fe013c6d680671a52076c4e5869718ca01e478c8ac708d212441d189390d42134418181750b6613dc52f8839015227742138f0505161edc3218ec70cb6193c22d803700820e0c714868f01c236e42b58c270f3e1d4c0098005001600543318b7f009e019c52b8d291bfa379c03b4013850a051400980d500e63ac44f28d83073a06bc0848bcf165e050c335804a80cf2b1c00a800b0cc611a45bf8491074624e43508661170605d402789dd0f6e190c181806680f300545bf8dc50016198c3308b8310722d0c563846909220e8c49c86a109a205d42d980a913ba0eb4145830308b6262c02088d110e605ec42b81d9090501de34b89330dea176c68b87ac80db00545bf84910606002c32d864f01b22adc2968537104e1e7c0a0804703e101a65c1816701d9013e563886f127205d435085b309a2013a033c83914be13445708adb0b66116c3da8a45060e0104189855f10961a3c386898f0cea18c45dc40599b0e069c6b18d82809f1244181862f1a120d64610811a808b2e0c4c5893900da20e40718a3914ba0112026c26503c900fe330897f1705004637a80051b5a176c68b80108077005400586611a4d00c63a9824d0061004e5c186ab009d002e0058013002a2dfc4a38220804b1bdc14d8d4e80270e1c005c03b1706004c5bf800b0606287441c88df123618c400a83fb014e2aea009cb83001600946088791107200545bf897f041a24e4009803e804b002c3c88b83107200545bf82df051603642348463024601345c1801516fe11a401d800b1316031c012860f10e5013601f8087182e2bca01fc30301f2088419683330746124414580d9135e239c5d886d1012200fc13e8067031a))) (q (q (ReplayFast.packedGroup 6 0x2dd45bc8005051e2dec50387cb129a26b40b180130e0214bc65f801d004e1d7a00ecb7f0606025200bc00f16fe111c5ba83030d32005c2d98aa91b8a281a00ccb410a822dfc31888e713b205ac16083ac802f1f4451e40158776365a007c01516f6297452f8c410a92003a00acb75000a2de2007cb7b11be003a008c00516f1003e3d58b7a801b1f2c5bd400b9b3600ba004cb7500022de2001c00500062dea000c00516f620cc46f800100161f2c49c81bb078a2d9c03a8a7d16fe188425a8b7b0f960e9c004867f0ed62b242d983c6801700145bd800b16fe0034303857f097a1274419879d11be1f2c0f08adf078a30bc02f8ceb02f500360028b7b1812002e00083a7000a2dec46f88330c421f2c1e28b7f112a12bc0588009985e01ba000c00516f6000c00488df10662874000879d1696169c4b480eb16f6237c41987cb047e24843a68b6701d221643208193120e2daa000c00b16fe00145bd800300121fb46cd832911be20cc37a8dfd1b5a389c006800516f61f2c000400d8f9607840dd81f3078a1d345b381871a52345c35180e11196295c0cc82431b72338435f89390f9629f42e28a1d1066237c25a80331efa345c617817d00b63e3479e86f51bfa33ac53d860701063ac4497800d1272262c1898ba3135a2c5433f84ad17c90036310849d06060034480814f043100360ad86c303663c144ba80430956273c4e8800e800300145bd800300122dfc0d488df106630bc49c83c5098e33ac000802114f62f4c24582c70d4e21a41688a23007a00345bd883316ce06ec50e88df13122db4051879700221e1a006c001001600240028b7b098e2f4c46f883316fe30bc1e28a7b1272003407e4011952e0902000c00516f620cc46f8b7f03520ed45b381bb17f21e0400080150c421a1c62489d313aa1fa2007c89f1771003662489cf13a21f02005c00516f60024419800b0b4e00345bf8bea801b34345b3864080172dfc004800516f6000c50e87ed1b360ca446f88330dea37f46d68e271f1a002c5bf8bea80171f2c49c81e1037607cc1e28c2f16ce0ed46948d170d46038453e89f914ae06640358f7d1b72338425a80330d7e3b1c4d38469020233ac53d860700160864041868f01e226b41138eb10a2205541898d87003a35841f5819b002e06546f38f05016e114c0bb844503d5002e675867f0c0e00b2004c00916fe1e82004c00516f600943e580091a1a2ef400583b480132dfc002800912ea07845f98011001a2dfc5f98607000a0784007802c8023373c02180cf093e1a4431183a709f21c9a006c00516f6009449c87cb15a604ec52585490d95002600483a7168a2dfa004c00516f600940048d0d177a1b2a004c0050d9600145bd8003004a07840148d170322389c52b8dad1a52076c01a8d9b033236e4782800916fe3cf401580110d7e3df42e28bf31f1a12d430380cf1bce3b1c4d38285001a006421b843b0212014c0e24035801200145bd84b50f96232401a800516f623245bf8bf3001200ac53d848b096a1f2c01b8005019e078415680a5025500de3a6883b1a1d00d66a68d0e805700145bd802512721f2c569813b1496152400583b4805300145bd87cb16fe00a400583b4805300145bd802503c2003c30389390f961cd439b807514fa2fcc0164009805600145bd802503c224e43e585d50bd6293c4c585e90bc22dfc5db8029000a2dec01281e1149e00ac2f085e916fe2edc067800880530ed45c9849d055a00a2016c10117d100ae01684b50c0e00ac1d3876e805b1e845bf402b800a2dec01281e10c0e24e43e58a4f13162dfc5f9802b000a2dec0128a4f0c462dfc5f981e1019e0022015c3b51726127415683a7005329ac0238d6880130294004400d9e0a016468b8f051a52003402980831d61009611886270d0e08bc12c8b7e803b361c5678d63032d005639a87370a921a6c4868b6a80272dec41983c4801b09ec04289e5001900460028b7b000636b44578a571a52389c6f38084801b360c11481af02a6301a005c00511be2dea004c303093a1a442444005802a002c3308663170600145298b41038e0c6a002c00500260a2c00a8b7f0606002c330865b0c9e198c06c846912720eb40048035002216cc01484d1004a015c00683df07d6311c0838525028e05240154011801200d45bf801508d21244145830301b2004425c8041135e021c083803900c60dea008c009006a00540058661170611a45bf84910746001458e828b0606196c32780d9107200443188a270a6e0f940a08106802300fc3a14009803a005400586611706198c5bf83a3127202a4002802d09a214744d6800900222932016c01d0b66005400586611706198c2348b7f127202a40028b1d00260a2c06c802500ae20e40068be707be316462389c5130e05445648a9502f50096437802c803b005400586611706198c5bf8491074624e40548005163a0c0c00e84d1135a20e44d18011144d007600a800b0cc211a45bf800505160364006801d18862a5462c401d802a2dfc0058661170620e418180050d1e14dc318803a80230f8c1ef8cd109f1002600a800b0cc23044002c013051600545bf84910606002c32d864f01b211a41d1801d006e00246e2804d000a00d40238131009609940924005802a002c327865b16fe00dc0048025000a36b40048d290d2e) (ReplayFast.packedGroup 4 0x1d32003cb6703760c4a001c0071682000c0078b430c622dec5bf830300122dfc18185a3093a010411e40098f9600243808541002e0072004cb7b16fe0c0c49c894d093a005c34c8bf50082239c0ab400796ea00145bc400396ea000c0028b7880072d045a18b7f060631043188003066a06dc2598a850f3e2de45b380071962005a003cb4316f6237c620800f00122dfc1818631093a2fd40538593085600343a64003800e3df44a18b791c4e2dec0088f3d001e3b1c0048b431e322d045ba8b3d1666310437a80030a0200544de8dad1a2e3c1469481911bce366c35087cb03ce109c52b819900162b0c0c38db9134e1afc4b68030800f001c5bc800f00122dd46208005004622343e28b67132a0b12003cb7f00260c840088b7516f6001c5bc4017893a01c200ac0050f45004e0078966802318c45a18b7f06062dd40668491001e3104009801512860e8c66a80170022011c46f87cb129a0dec3a6829519cd005e5bd800516f1005600a800f16ea005c2d987010f962dec0028b78802f004c5bf8b4309220c0c318804103550056009863116862dfc18184910b460cc402081aa802718c45a18b4116fe0c0c00a80130b462a4c19886991855004e3188b4316fe0c0c00a8013002e0062009cb410a8218c45a18b7f0606005400f801b001e)) (q (ReplayFast.packedGroup 1 0x45bc400396ea000c5c1400180022dd2001c00316f600145bc400391be21340018b7916ea00040028b67000e0c6c3aa8993132a157c479883510ca) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080060000080800010000000000000a000a000000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080060000080800010000000000000a000a000000010200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080060000080800010000000000000a000a000000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 85, 87, 101, 103, 156, 175, 183, 205, 206, 219, 235, 250] 0x4000800080060000080800010000000000000a000a000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
