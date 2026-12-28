import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77214ac29d05290ebe0a28212875b2794329869887430814319862c873f214454d884e873b216c4d6884a872b1ed44a787d4871b12ac23f438b910e22444f9437f90b20dfa1c2c363069a0e0e189831503b90e060d0883706ff21740f24295852a07721bdc09d04110da64f286a115161a6a1b3c0fd01fe07821afca410ded0d6e4d38486868b1fdc3fd81de8683084c517820e867f0de442c8852834320cc0d0883686130c3418481dc866f0a5c144433585c60ba40f043339cd239e2131c263199d0cb61318ccc8653098c665432384c63322190c263198d093e1278be6863f093c5f2431d849e2f8a18dc24f17c10c461278bde84a7094c5ec430f84a62f5a179c25317a90bc61298bd285df094c5e8425584aa2eea176c25517710b7e12a8bb685bb09545da42d984aa2eca169c00b17550b3e13d8b54859709ec5a942c984f62d4215ec27b169d0aee12d8b3284cf099c59142b784ce2c82134c269162909fe1348b1284af2c1413f825715ed0ad613f8af2854f276c3bd42a593be15ca150c9df0a4d02464ec8090853f1e44478428986ba0d32143c9e50d4229d434f42858c9a1a7a141c6a50c761a1213ec0f313c109de670879319c5098e6618001198906960d289e480972784077804b01e906260c4868680bb0afc02e82c684bb1a14537868284b32cac2b08b2c84ab2ebc1028bb084a72f345e781538cb2054c4f24251977a289c5df424f97b6088c5ee40e197362e645108b6e81b72e0c06d8b848017002c5ca8b83170a04ac005827904f62e540708b4516aa2d9c005827b04b62e540708b9716f62df45b78b6316a60a0c5a1412b96b2287c5ad40e1970a2e0c59d8a171679002e14280e104f62d5c13c8b4904ee2ce41338b2902560944129825504b2093c0058e771cea2ae2005c00b158d093e1278ad484b3097456f425584b22bb2129c25515f909461288b0c8257098c58d40e184f609e412d826704d22dac5b68b5916b62d545a28b4716762cf459a8b23162a038412b825315ea2bdc5788ae502562b8a070cb0515fe2c04070827c850b09ec13c825b16fe2e045b7828116ce2d545a3828396662cac5088b2c85032dbc5ac8a1b16b509fe13f8ae103f62b8a13fc25315c909f62f289e084f72d2c10f8b4c84f3096c13b8b3684b709e413d825b04ae094c5838b0916022bd457b8af115ca049c571427b84d22c5a13cc267164909de13b826904c62c6213bc267164d09a658780031621099e58e8201163d098e128825b1615094612a825115f5095612c825515d5096612e825915b9097612e82631cea39cc55b426380162b1212ec24f15a5096e128825715f1094612a825115d1095612c825515b5096612c825b1ce639c455a425b80162b0a12cc24f15a1095e128825315cd094612a825115b1095612a82571ce239bc559425780162b0212ac24f159d094e1288ad704a609547368e6b155d09560058abc84a7093c565425184a2094c7378e6d1561094e0058abe84a32b34127c9dd1591002e4ec8aba80130024536800a84970024535800a84830024534800a847b0024533800a8467002452d800a800f0024522800a800b00145018006844700145008006843f00144ff8006800700144fe8006800300044fd8002840b00044fc8002840300044fb800283f700044fa800283cb277c4ed89ee83c327744ec89ec83bf276c4ef89ea83bb27644ee89e88397275400541c793a6002a0e2c96d0015070e4b4800a836b22a400541b18f4e001a0d7c7a5000d06b63d1800683531e8400341a18f3e001a0cfc79b000d06763cb800683371e5400341978ee2000a0cac76d0005064e3b5800283231d8c005418f8ec2002a0c6c75f001506163368006830319ac003417f8cd2001a0bec667000d05ee332800682f3198c00341778c52000a0bac627000505962c4800682c7161400341618b06001a0afc581000d05762a6800282b7152400141598a8e000a0abc543000d05562a0800682a314fc003414f8a7a001a0a6c53b000d052629c8006828f14dc00341438a6a001a0a0c533000d04be2988006825b140c001412b89fe000a093c4fd0005049600384fb0009048e00384f90009048600384f70009047e00384f50009047600384f30009045e00384f10009042600184ef0001041e00184ed000103ee00184eb000103ae00184e90001039e00184e70001039600184e50001038e26d800881bf136400440d589aa0022069c4d30011033e25d8008819b115400440c988a60022063c451001102be2278008815b0e0c00440ab850e0012054c2850009029e1418004814b09fc00240a384f60012050c2590001025e12980088127093c004408f82c60012041c161000902060ae800480f7049c00040798246000203bc121000101d6057800480e702b4002407181560012037c0a9000901ae053800480d30294002406781460012032c0a10009018e035800480c301a4002405f80ce001202ec0650009016e030800480b3017c002405380ba0012025c05b000900ae02c8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12d2250c8ff120212bc25045b5911e227444d84bd06a5014602689e500a2256434c44758b2a11d21f0c20107c116ce126875a890f172c53b85d08907279c2438a59090503ce07980f68163087c05845b18d3627922d3c48713cd11fe23f89e6891312244f34007800e1d922c9c69d13c9163e34f89e48b1b00043b9423d847a25ba26bc0050f51092e12584d68b17087c2c542a5813e0a922c4c00104bd15160018544846708cc4554587840a04a22c2c2230cdd160e100807c8b0307ec01641a7834e2792036c00300d915fe102862c8afb092c4e840098012275a078c0f113c103be07789e0890312044f3457b8bfe27822a6c2010a9d0b7e30189e0859317e44f042698c022782095c5fd13c102e616f80b9174603845cc8b9b174a183c5c28b8916e609a45ac859b16b502e62a682c9170a2e0c09582c91706153405c826916ea2d7415e852704b20adc13f8539056a2bbc5038af082572dbc5b9812b04d102e65ac80b916b511ae6be846b1afd15de06080bf03b915d6398855f0b991586361837e812315840484573983a1ab460f45718726077207ac0f513c10a164f286a5050915964f2836909c21aa40f245398a722c0a164c2c91719126624c8e3c8ab7126471d454d85922e3a12cc259165d149e2938b3e8a97250c49544c78432085c0f0826b098e0b1a0f7c1eb145207ba2a4ce1712a638622a3c13b011e07b22a1cd3305d634d22a0cc6d0e1e31ba29fcd7d10be35fa052c2bf014a0b0229ec00503c114ee654824d194d148e63d8c7d18da31bc6308a4318b1141e3a7871a87cf0b1c50282c280ef01e403b81a480af015c29189e0871b24dc27c42d386a2293c1a542cb92b20aee25f8922850309bc25183b884f7216c42b89f284f31ff412dc38d13cd095613784950771093612a824d0ea6279212ac75713c1094e1f389e684a3279432b82a6849f04fc23d40db871e106c1dc40d983f6141a005c2510a76093c12982671796095416582bb0016096c13c827b17562e645d68b59050203645ad8b9b0b4e2cb206ccb33168e036c5ad8b5917362e6459d8b3d01b217544f040db96aa2d0c5a98b6916f6036c5c842bb85762d8c16980e116ed0b2e16980e105962dec5c9800b175914ee5f48bf284a3301c602853b17ea094229dc267178e0c3c18f82ed97d22fc2133c2ed0a760b245c9826705962df229dcba905922e345c18b85174e2e6c5118b988593099c5bc8b77050209a612b8b5e84cf095c15d8b6484af0b2429d853d04ce09a429c82568a7b0964598453b8a4e2d0229cc53913c22bfc2918b008a732bfc02b8b008a6f32d40038cb68a6b33bc0028cf08a6733f414d8cfe86f314cc4f08da906f236aa299cda9114236aa298ce0d085e383a24cc9e71c72126471b452d9cb2092c72d42cf9cc2002473142cb85762da4167852704f22d1215dc2cb0a5a096415d452d9686149e59d809f167914965cc8b9b0c3e18640f245119a5a35046a18d331a6a349c5298d1e8a0b0794281c21f03c11406286868689ff193434e44fb80020a4c27d44fd835e0792278c7e109e113ee132825e89f324ac54e892489ef156c37b44f5922a23ea279c3650aba17321f8cded07e237ba278c7e703c913be49b892889cb0d8c27244ed8b1e142c28344eb82a6027c382820889d327944ac83ad09d21e3427344e9897e1f52273c3ad03bd13963d787b50699138e4f2869b09c2055c0f244e193ca0a9c0bc869a89bf0c0c17c81e0890b12144f344dd916e22e40ef44db93c217f425b84d98c120792263c215042e086c0f082f5098e27c226ac1cd039e0772269c2c700ba0f041dc80ab01020782051c0a303c1105e20b841f13e113463c8885289930d8c1b285ce898f105c17b82c68983073c03e44bf8f5a1ecc0ef44bd816e278202bc52500ae279225dc3a50746077225cc837152a20e225bc9e10bfa057c2fc41b190a606c442444b5842e0842259c21903c112c649d826f057d12be30d861d13e51286482890111fe240c0f28615093f185c4f9448b9bda241c6f7447d90d221ac0f2447b83d2283c0f642a78d3227920d0c1a1106609c4153422998da08a463744798c42188c4f944758aae1722239c6c10d7a27ca238c69f14e21a72236c7330e3911ae431886103c9119e484890f13e5118e474884c88c3230c46081de88bf308c61c445798da0874637445590a629ec42640f781ee2782229c38f076911464298a7d10a1113e1fb89f0889718d431644478ca623c221fce21047a388a0d8c163036110e66f68def122a245c0f240f993c2091c07c443781f22782079c9e1142a03ca219c34f14aa0d2a04fc09f0ae22782215cd571ad110866da82331b6d100672184008833125c241441194ae121a206c38f0901102e3c6819311ed09061208e4c8803090472543ed920223fc4f943e987120f621f3c489147a11fa1f2c5ff14e218021f1c68102fa19fa1f0c58d0a9d0f7e367862c87b7126c24243d993ce12ac1da43d792b2249a1eac68107a71a9c35589f287a337b41f58dee8483391c1208e48879f29641a943cd879a27821e5c9e10a420f2a1e6c5f914fe17ea1e5c9e10e9e16442fc43c98e661d3c2c8871e835706ac4f243c78f161f521dac9e703a20ed20d8c1b103c90886636822118dd0ed624b84868767090426042918906279a145c2910516)) (q (ReplayFast.packedGroup 6 0x77c31986c48c1b182c30689f28edb09c43b5c55f10651da653b883a8ccf27944ac85210ccd011601780450b011d9e21e84128ecb1e4447e476392b214843ea4761806a16023afc155029e171a1e6c9e10ade0f3234cc69913c9192e4f286a50c960a1a03fc09900fd06b635281e482c721240d6885302c607923adcde70c561a843abcdf71bf20f446ee8de08ea71dd42c6427f9bc237ca0decc1d037a307a12bc57318160c82070c25701c209fa39bcd131a4d1aee60e86bb183d06de60e81b7183d1c5e0a886808e1f0dfc22a839f0f12159c0f246f5977e04fc5de46f393ca193447c81850b1d1bb642e8567109d1b766e88de083df022411681ee8d7f1b744f246838d7e1a0a375cc45189911f66be847d1afd1b9e09e83be8dcb026c05846e38fb22a5c3ed46e199a209c466946df90a6058c42446dd8cae254412881430b1d1b6e2bf81de8db335d46c3407f80fe160a271c11f022e051c27146d386ea27820d6c78510a606b43ee46cd8d9a0dfc42746cd94fa15a434846c58cfe053434246c1926624e44f946bf950a1a0235ec95104a11ae66ea86b39bca37da356c791129e1f72350c5c5084209042ad82ed08020c7a34fc70d03c90d461a88a5106991a766268c608d3714644ac87da8d2f15642a6469186fe07943c288528d1b0b7c53d812a8af7278430385670af51a2e24d8480886b10d420946798fda1fa44f94677817602f40ee467392c2110c3ea4671884600f415f466f841a28ac107466d92aa0022335c16d03b919a6250865d0a1a121a333c7d50fb2067427146658262059c2c3466392b2248a330c2c114920b1232fc55d0c0e173232ec903120a079232dc937125d15c614b80bd0c7d0e461c885708493090c12489f0806300c405e81690b0119660ed81d903b9190e01a86428c8f09940ee813307320764322c14b0b0d190e137842d057d18fe01981730b0118de2ce854c85530aa415581dc832f1e2c2c64195832a065c478462f8e5e1c8a316cdcf1bbd0c8e6e28da10645175e6c08d908b8335746b745bf9a72353a2decd0f1a4514de6878d288a6714dc29945bb98e6321a2dccc73191915e61888c5c8a77312462e45399892318a16cc2d91871013e0278c148a6b2fec60a4531809e303a190cbfb181d0bc615b853b1a750ade13b85351a4909de13b82b705e20c8466c427784ee344215bc52f056e170464f452f8a5a16fc644452d8a0a16f463a4505862216ec62f4311862216e4625431185b214e461d42d9851614c4612428b809e0c44608404f85de0b645fe402d801e00340fd804f051600b2181c3030fca1fbc17c850487bf22cc10286530c720f7a293c8a50a5d12664e2857886fb272c3be430786fa0c1a04ac37d0129095e12b85d684ff095c5c4827f0a5a2e82177c25705de149c5c5443f887e12622e5c43f0b9517162e285ca8c5737ac6fe46299bd237f2313cdeb1bf518966f48dfa8c2f372c6ed46139b963762308cd990659180e6bc8d8c8c0335ec6c545ff9af2362a2fecd571ad517ee6ac8d688bf334bc6a245f79a6235122f7cd311a8d17ae18e8d1a84c7324c13145e7992a098a2f1cc6b18fd17866348c7e8bbf31ac64045dd98823152005c00b186117660058c2e8baf2e2417742578bae095c5b045d796ba2dd2167ce51059d0c7e72782ce861f394472a42ed9c9e395205cc0b918310ad605c8c16801702e40058c1a84cf0ad45ff40b98bae0bb418f830f0172099c5e445d7856a300a2eac2b518010b3e72982ce8483391412044999c6a12622e5ce330931156e717855a887f382c21f45c59c1210fa231ce0708c510867028462865b369c19643299b4a0ca21bccda308420de46d74421884236ea29dcd210a6b09dc686431d99be0c7218dccdd06350bce66d82f28a67335c1784277864214cc29a8cd504ee339229ac53519e514ce2998d0084c7329413142dd99460b7215ecca1057914de64e82b6864317041908537193614ec65545378a6e32e22e0cc850b7f31c42decc5b0b77311c2dccc370a733084298cc0d06230b645fc42ef973e09fa16cc52d0a620c441778bc1173a0b62298cbe917d514b65c3852796ba2dc212ccaf104b10cce5778258859f0ccc167852d1cbd0b3e1678e6686670ccc293852d1cb9149e1678e64887f10fc70f85311c2910fe21f8e2888c7118c70e85311c25118e21f8e26865b0cb41bc8db2865b10846df432986520de46d84329884236f2191c32306f236b2191c4211b710c7618e832304ee33b2191c53519f50c762998d0886370c6c18e827719d50c7629a8cf8863714cc68342f385e60c6c13b8ce8863714d467b42f38a663412178c2f105e609dc67342f38a6a33d2178c5331a05098e13182f10a7632ca178c53719810b7619682dd0a7632c216ec537197d0af619482bd0a7632ba15ec53719790ade19182b70a7632b215bc53719750ad615a831d01722f1417942b597d22fba13fc27f06360bc416e8bc284ff2fa45f64259857a149c12c82b704fe0ad429c425f91d6118a051c001058e0174051825e8aab016c07f806102220b041b285cc89a312b426844c1840202742604129840a05c40a5812889eb1e1c27a454f840215542a744ff93ca1a9427f44f386c613ca059c6a90a0101f610080b3013a01f2276c1fb09d9112e102844a896b080426044af828a) (q (ReplayFast.packedGroup 6 0x148c2a086ea927722e41c6484393ca14644214919895a12ac47946af938215b4038458f93ca1934357858e8d8730743618c1e92072794290874f09c1209669987ef1a691a1622b8c7689271b1441286848497124c12549018a3e1f5247fc8f1154e23ca477c6c7086923b628c88eb8fde1f5a45ecded1bde245c45e47358dda1a42395c72b0e6a27ca46ec5190d5216c246dc00503c9233e1bf88950ad20e7a06dc0db0836233604083c0919715ac164480190020e02372c0890dc9225e42c88969193086c10a89f080d3026c03448c782a608422a7c5630a9d09fe6e8827e8cbf19542bf45cf8b9e29bc32f46158c2a186c21c46e199321d0464b40b98dc202e445f8c12817302e461548bf983a307c6058a39181122f66f687d91bdd22ee397875a8fd7252c3f587d688a7114c4f3459f8b3a167c0ef40b18aae1532038c849153e212a035c89d111e0d52032c06b00e2019405848b586ba09bc02e48af9aca37dc455cd751bca361c1948802915323bc6ee48a786ca20da2f1c28d0bc522462868890914b1a9431e86849147195c4a888f09143010406c48978ef21a8244ac37f03ca1e24429489182861e6a420c4bf10191e861b089f08bc70d741aa45cf8aba181c2e743cd93c2226c1e645df8bc6177c6368c6f18ca290c62c4617894a204220bc59b0e390b9e20b82e6866721044f3432d8666185a179c32d0c2d0af615e82f2856b0ad461546e1817230b230bc7a10c2d0c763d08dd686370c6c370831d1a39223618d8d1888170c6c68b41898a1e06220c9c1930f1a102c54688fa9037041c40d46118e9e184226dc11d09b5182e2c887470c1604aa31bc41b085e13e22acc6d10ab218da31fc29d0c7d1dc608487709117146c27646f58fca137c3f786f48fb30fec3ec48878d9e18cc2bf45358a6614d207ac9e1013603d23dbc7b90f6e077a43fc429084a27c243ec4bb0b110ca66ca832890df1484153486d918a1202435c7fb0ad60e7a434c50f057d219e285875a90c718e42bf481b81d61fdc3c7881a87c3155c1f04861910208ca421c6a90b2515f64d1857c908312042c1883a907b1dc40ef483b872e0e640ee45098a1203621abc37506ad1dc607d80e70d921dc207bc9e101ea282c07b46138666184a417cd0b1a2520b617e830113e101a64f080f5141a10da032c06500d207aa415c8ad129e196a3d1cd8306f31e8c6c98378837f209c38d410b80420064259809b0cdd01d660e81bf183d01ce085860f13c101c6038807503d501ae035807303d520a62e68a6f0b9d06b635481ac8ac3307460f86bb0ac1209e36b86d503bd20960c281e48dcb008400f801909661b92409c09f1025208e5cd8b9902161e044f04821934215f240fc71f15221c72180cd33060234d240dc4dd0eee163217ecd3505fa34ca2ebcd3314a634d2191c5d7064516962d285a308c120664618922872b1e441ca46b98e362a04391429f929e0a7a0f3c0a903c101be0f3806f03d908a66308c76836710840ccc7a10d7100de01b81b303310886114822113e11b961b386e48967085c2594813843202c2408c9e709560744241480f80660afa1f2c3e513c1203628f880b8a160362227cded1bde0fc4227471398da1c4c63748078586291c16044c78836131a3ecc3f903c224543ec48059b0e37dc6ca8de50652200e3d08dd4900315740f247ff813e21223fcc8fb151623d23f9c04901e51fc6398855f0b91131e3308039098d1fb6397871c8fc304d40f347d9800607923e8c26f09a51f263c7858c8f87084450a820c8f6b227442947a98472079a3d3c1350771033605680cd13e118be01c81e0886b1d24317406784fa019c0774337899e0cda20acd1f1a7e342c2de41c9882a10d20e0cc1d183e07040e481e089b3181c26c477d8a4204aa3b4c101020627c23adc641126e19fa206c9e7092a103237ac22303c91a863b488348a9315243ad46118b221c922eac5490d410cce3be861086470ccc3be832286f31df41bc45338dea175213bc6e10a65096637a86e104b209dc69442f38dc20bca296c6f504b214b4646431b8dc20c6a2f5c6e10bd50ad637a82b484cf1bd4133404f84b21bd402740b98dea02e215bc6f50dc2096415b45798dea09642bc45058dea096428242f184b21bd437082f11a9d14c612c86f50a6114be37a82590a5d1e9612c86f50a5a321a16cc6f504b20b62145c6f504b20a2a177c6f504b20bba070c6f504b20382188c6f504b20c4463145dd801617722e2c5490b8910fe2a4843e8b9715242e544638a92118a210c5490841185e19986168c270ccc30943298efa0ca2196c77d1b360cb23d1c3331b8d1e861998dc88f3f16542cb81de8f33115c63d44db93c2047c28a84da8e2b02cc28686a90f311c4e38a871303c91e760f2865d0f0e23da3cdc6870f332a1c34047979a660c0c69a476b90f61daa3cac0330cc11e4e290895f0fa91e2e149829903b91e162b4884c8f032e6c3078b988eff096437a828b08be0b642b98c0a85cf0b04172c2e505ce27c23bdc88f10e91dce2a48de70eae18ac2e584210bb309042ad84010ef5002e37a85d90efe30240db877300151dfe15a800a836f06dc5fa43339b8223146e1425984b2143c199477d9b3e22146ce477b9cae0b3a3b9c267017110ee21d84128d7b1af44f2477183be118432a83a08edf) (ReplayFast.packedGroup 6 0x160405582d700561124181844d060e0c1206dc9370e2a27e2035c9e71326100c1fe8407081210143b3844309261c5c4428869057e0b1c06d844307fa100c2038409080a1d9c3c8868b13ce253c49b88ad0c7a19fc09f86350c8a01ac4fa889111d527d61bf89eb0dc60e7c26884bf02be094c16d89f50ba1036e22984970772036c09f8135031219fc035891f123a1ab42888179060527d62b883828dc70dfc4f58563073d01ae442889d113601ac4ec89e101820e0a249c44307fa100c2038409080a1d9c3c8868b13ce264c4a785570aba25bc2298497095a12041dc83c1062a0c4c09f813503ba07ec230851111f613d40bd81e50926143448f868702af055c0a186e292df1e4449b88ad0c7a27ac448850d0d8a1a0431a815712dd27ae4f381e50cba225c4f588fa8e2f264c1fe8403080e102420287670f221a2c4f3894f13ea0ff42018407081210143b3879113ce253c490891f0e3a1c5c22984ad0a2223ec0bb817b097e0dfc0ae49f593ee24dc40d88ad13ea12e24fbc49709020ee409a838313ee203c2e449f9915a12e2407c363101d27de434850f06620b0c2fd858113c2226c16d44b989720dfc31ec9050c7a23e40bc825c8e2f143438b85d293eb224428686c501b21e6c31a815103be155c2e949ef915a196a4f6c6a90a1a1a024f5c4ad094a169a4f4c1d30e39275e2ff86128b9b30244eb89e4829305242e649e386e20d641a749df910a21ec1a640358f2200d2028c05103bd02c62b680b093af14c44eb49dd86fe157425c49a78b2216644d349db8a3e0362366c7f50d992766442887b069d065e3bb819693af117c2b9489f913e0022338c7f50ce1260e10a82129283266435ac89710011ac63bb8832833f067c4c144db8d621ad40f242c993c20b240bb894085bf136426d851514f60b7a4eac09b04251426289850903bd274e04f82128593278444d89e50a420b240ad84b7897e12da098c1310b0d27464e0829e8d17279c185868a939f087c0f244b793ca148444d84b70ccd26ae01789aa939b05042e349b9921a244c4f949899372077a4c1c7db14e61f721e2c3c50781250e3f281e48adf1e442b7490192021182450cb99104601640f0456f913615bc4e080708eff055434d455b8a3e2282200c55b080112364f3848d094e169a369c4a5134a0ee20ccc6d3131206623b9c9891285098e369898904c515264c485488dc326243b9468593061a143bf45d5931217522dfc6d30b7d09664c186850dc20962296c685130614b22fec6d30bf910ae369842a809f1a1402745798d0a260c2bc45058d0a260c28245318d0a14c2297c685130614ba3d2c68513061e9216cc68513060b62145c6850515038634280e088bf260c22f431193061a1418845dd93061772005c9830016310462b424193120902200c9890801272e3698d529393260c61f49c7930630f24e2c6d31aa926ee163805d015612ca020c041058d19c63d7867091471cc42ba88a3090d26e6230865511e126de3af87d6936b226c28e87d4936708141c149b1938222b43c888fa80a3194402849ab80861602244c9e7091228fc24049a9938601c24c9c9e708060ff4202894f07b2114c09e8497131e270c1e188ad0f22264a4d3c9e106ea0d2a4cec34d143a0d52020c88500812666326890511f1265e01683828e17074c38e469f8e161a7a4cac09b01e1228e2878885057d04ce0998586806b2704451402d806a03040164993920e23ea4c8c0350bf5263e09e849707711d8e44d87628ef715dc1a5467190f616643bd42f186c619c215bc9830da61a1415b85bf13160bc22ecc9890b9617622dcc5b9057926360a982a69317175c68f49899c7e270c72046d39a921ff46a5452398ce148a219c59b0b221b4c2194987826619124c2c7f510f620da4c1cc3303a630d23cccc5918ca1e622dbc9e7092a0c2c240412b825616dc06c496586aa0d944b2496393ce258c23f4981878228a41de497f80be0782457cdf31ae237846c188ae92fb0d8c4b8497b8aee27823d8c8031bc91eae3d587b103bd25e61b5880e8cd705bc33549778b7609da4bac26f092a0f02020c0410b9106760ce81af0ff10896636822518dd1b9e1c784970dcd25ce1ba80b7069d25c61ba80b706a525be25f86e292db0c5c1a54129826a04a24b5c4b304250bbe177868596b2166c5ad41a9989e3184342419b833606a43fc49698a42226c3ef4967881634aa4b2c55f1061103624a838f081a28fc24441b3865206ca373c41d0dcd05760ae815b1099258e530848492c31b3c36881de845b0cd411682e485df0bbc0708781170925764a888ad125123e647b8a9b11f1255e0b88173070501860b7816d0705016e4f3839b1021016602d8061058500ae02c802b05851e861ac87a092ab1cc438e49539a66137c69a494b857a31dc64548fd9a661bd469a48af86f2374216ec65711f90b6e02b82db0fa90af637082bc84c71b842ef8c6704c631ec2f58c8f0bf20b74215840b0bfe34ac3098d410c4a355445785d484ef1b8413b49498dc20b722f3c6e10bcd251e3708262856f1b8415b42f18dc20bc24a1cddd063a37942a4862b1ba217546e6848b1bed17ee060804d0b011446256829e8333344c69685110bde35542fd8d650bfe35d43098d870c4a0ca40cc85d49283279429082a6927f22e443146eb98f6)))) (q (q (ReplayFast.packedGroup 6 0xdfc32e84d703c909164f289e10e9e091216fc9e1023e0b7a522c0050965290e275839e85130c2c144452d8eea20e215ec52d0579290632e88fa947b125c41d848081c71e44071458b8ace162a1f0c56b07c128ee0c288f28c9718943254a399076122251ac83b131d28ce42e8838945f117c29c49939ae2361c4c945bb8af2115c2dd4a2d913a0b4a515c30b0bc528a628d82a68ec712fc3b144d78f121de426b47638f221d8a513c72315061c724e5cd3f139528961268722944716441824a218f661eb44b04575910215d250fca1118ed286e1ae835294332e6c0888b98942f1d1c3904a15894a12544194a138e621e7c38e41159732044e08981149423150462c4a07940e09da3c3cded1bde10e4281c3fb07f2140a0cfc787033e23ea25bc167096d283e12380ee941b347c69343c187f20f023b3cde50dc218ac6e88dcd09161d9a505c7af13ed282618e8de48543015c15041c18fca0be413b81c1140f26342dd44f58d9213d21dec3bd14c20eda4a1cd331a6a20944a147d98f2e06720a4c1490b91175e48b87d8882b272c2eb8414940b115c63b4a03894a120a131c45f04c5067e0d7819e9403323c4a449ff8d8e1cc439041999c5a066211dc4c506c208ea4fec749104e1ae24fdc03d0335137610084be83cf1374495406380c6079a4fccc27138d27de4938aa9124527d669e89ca85eb0bd446449eb83aa075c0ee4263989e098a4ddc6311bdd264e1948d83132517566a085ff138a184c6b286251aea17524dac45f189d237e47088df1065264e1bc877290df1d3c437498d88be14ea4c3c7490d721b5436b896f88c20b2a106c98d041925066b884db9a7a272c6b041c1983a307c0e0821f09b5175640285d491d7001429247a7900638b43d348e59ae21e8a46ecc8b0579229622f8c4f18c100ee01d82e905851e9e6f287679bee10842ec4115822a27c220cc8c5083108ee11d824a858b0b1c50482c48dc7125c09e842d10760ee2297c52f04ed1ace216898e8cb71894401864b8d661752324c39910761e2c4c8463187f20fec0f045bf93ca1d2432545598646374a283c8dd13c913d632a8862816b013405a863e81b3167c0ef851d01b112e631886490afd12de0ec89868883193c48b88f2881308fc1b6824a880f194c4434405892e1e9a201c9a3133e27ca1fec59f06090f560ef83318ad61562182c74f0a0e2a3c38f424593c2279425b85211136232a113c4a7091e169a0cec5bd0b7d04b6096846083370d8c15f41578ef22392071c4bf1369036e4f3830b0819033e636822718dd02ae32983a080d71e24371402b93ce00ac18b819c8057279c0e8806b0b2e16541fe8403080e102420280ab13ca1d9c23084430b36279c2c889e113261ccc4a7868b005624dc4b780db022e157442e84a50972169c06789d881b7165c2ca8461126e25bc44b863d022e157442e8801106a16b43bb86350cfd00ae22183fd0806101c20484050ece1e4422089e70e66253c4c084970b4e12041dc84ad062a0c4c09f813b026a13d414f88fb03ba05ec1fc802b0bf6011448f818903c2087c0ab81e4819f227426840ab93ce07440cd84030c2e279c202840700d6166c2cc859113c2100c0cd84a50b4e12b4071868b0b2a264c2cb873307fa253c23080ab019e279c2cd84a50b4e12b449b8331133626842ae80db13b20f5444e8304819f26041dc80af019e04fc059837f053e1e440a98657109a214c04f889d042a084c122834e805719fc015850f0bf50c163a880088337279c0e8840508060ff4345819b114a0c120cdc405080601ac345840713ce16544c985970e660ff44a784610156066c03589930e66196a0cdc4970b4e0ee4256813f01660dfc350819b10020794442821f09a518d631a879e914b264c4a7806b0b2e165426e8937125e1ccc38a880d0d6a16b4475465b8b2e1654230894f126e196c45285ad11d719fc31a84be914b1c544a043d5910216b41ea489182a2171a122c2450f41210604d81e08b0f04d42c3481b9a6619e469a46098a1a182424347838f061d4a10ac21b042a1e844dd40ab81562604406c93711491cd644d87348f0b0a144f281e50a2a159238bc35d0fa101ae399806a8dc7245447946ab8f0e1f943eb46a781ca2102322c78908a9124e4b08954878b1a9431d868680d701ac0e9871c860f21743c240b18dae02c2182c9e7092e0f142d3406b880a100c4f3806b062e125c244406b880a100c1ec806a833b279c2028403092e1222035c99300d6279420284030d16279c1fe894f0926264c03589e5080a100c34589e707fa101c4428869057e06744428869129e24dc4528715115a1e6c33f86a70d5618d4183879113d60dfc44188810dc6158c44c8304860f12fc40d8306833b114c24b84ad07720f04269813f0312087c059867f0d4a079448e837f0339124e24985570aba0cc42298497095a12041dc83c1027e04d4059838303f61184055837f033a0792249c99300d6279420284030d16279c1fe84070812253c06d8453092e038c256848107720f0409f8135027602cc1c1802b123a02ac1bf88390336079410f84d309e6057c3c8884c866324dc4528715115a07943c489ea833b1e2448a819b033a135a183c80d03bd0c1642682d7935a27ca055c64d122e23e2015c0af13ca19fc12e88690a1e1a941ac83310586) (q (ReplayFast.packedGroup 6 0x38a56dc73112c22a7256cc94f0b4a293a547c71f151e1c6a492c925124d28c655a81a79462069a56bc9c10ad201c256ac59b0b320d4a38ac7330e2921f643e81dc830b06140bf825c888f230c4a88446878b1cec1e2496992be25a2569c95f11fd1ffe3ff843685ef091c034404187ce0102116c217043208b417b82ff03c12b4602b87d4959f1d143a8827a83db08d40f64acd8ca61b6a09bc2390966019409b847a95832b044f3492595562492565c8c512a2248a12bc53313ca302c60982568dd731343cc8c670dd529d64af8a74864b166c1a5431184de0c9206cc4bf01b106a61778533182627e462783110352117a564cdf70bb310842ec454d8da2153226ac9e7092e0e24240409989aa12cc04c4a0f840a1e7a15ec50505791e9662c87a4937326e46f648559136159c42a47a993c202745074085810a1ea2154c1dd055217ea4c1c391130506f62b1854c8373307460f857313ca06f40dc4ac7813e17c40774a05913a1f524d4c791135116e63c8889b0fa910ce151843288bf0bbc2998c1313f20c8422f8a05188a141422b85b8958b22741ba857a958719ac211841282e30a8c0b84ac189560a420b8c17113cd2afe36084bf129e24ba0f7c23703dd2af6361878695772a8403247a9827a1ea2556c885133905c61c78443099e2aec0b88aac9577106c2094ab9826a11ea466c8cd077128964f08055144a09f255ac24d15692ade1c1877a927b10ac2ff44c3927a2082204c1d30e390b862618408841f0744253821b041d08ae17182e9045509d613a82e305c1026604c866e845f19dc1a6422b845e08aa543c1ad0d4522c64588a8693df27ac532430793820c1a322c37f0c8a07923dbc7b713dd0196259806503c12a5e4f08995152d07f60fa81fd03d904a60e681289307077426a812886f71ccc1bd41ff83fe07e423d437b8f3e1c720dcc1b903c1090e123837a8237090c4c141198232046c0f0494186f225046c141eb93e2232411b81ea954724cc49743d5868a0f520b9c17315452ad60a98693034908c63978722845f08c411781e084af095c559c1b713f12ac63a187228f37143424381510f352abe33484a10aba20a2556c497071e133c244417182e605c41c14aa98f6e21d21b9c373069d2a9e395868080cb0224032482b8f5e20aa552c72f11bb258438e441f989a08a611488dc8813107c20442578a6a27e412b86a680d3278407e80689543085c550477b86ea1dea551c17103b92a8609d847a90c7269431c88630abe1cc40a9835f042103d64f080fd01e92a7638e8a830e452a6e1b1878b0b69294e39885990e3922ce63b88b28df3269431c86f9127d04465cd8b990222294a546c8c51245294e4118a53022928b647d8a8d11ed1bfe2bb86ff145a01c254cc14d090d2a5e08881e0952b16444ff4a93922a1492548cd410bf915064bb854114dd29e61b1899c86131e7c4ff42cf861229e2120c241059d213e4278a9710992a2e2528488942302d41c241998816066208ac11517351e4e3c8889b0f250af62dc8a1105790b7e08e82de945327943a78a28895b2234695425184a227921edc4ad07b50d5e2bb8356946715745194479973611e45cc425183be147c3a48250950f1ddc3e442f1852e0bc218fc4a509010bb6176831e94eb195c53a4a858c9a23ca540c6c70e921c920e0cd0b13ea272c6998d35038216f2531c68b14c60f6a0cbc8b7032d29fe070832094fb35044a44a7b861629e61ae899c87b70c2c1ed4a7792ee14da336c4f10cd91d664fa89cb104a16f43898976879b27842908759079929d64e0879111fd28166228c4d0a722812539cd771b0d20461c48497102129be622850508ae25da4e4c13f0779271e4f0859b060919b630e823285f726fc33642f590ba2142116c8c905f60bd2115c22d04560b92400c121022e200237cc6f90ded02c62ca80b0938b37b44838dee8bcf0e0c16945158a2a16c2284c59701ca14221e7c87b079d12e646186cf09710c6e2f3831a928f251c18d45eb8bce17aa187c9470bd50906120830e85db090417645fd938a17f24d3c9c51acd25264e28d64856b0ad44e440b981722722459cc9112911a9e61489c68cab166c4d341978fee065a113c22713cd144607386a688671664219440d881a279a27ac4ab0a2112de1cc84b6886322cc27a423b886208ea0c4c13f0311182e30589e08b771b544598655089509de2dd827687eb0fcc1fa836694db279428f87490d791fce4f080ff0fe5163e4f287450b1d29ae04e81dc94d3021403e49b9937237ba533c9e703a2287c51e4a65892e12022c4cd610ee509ce139858894bf35b42ff4a5d943e264614c8990810f021c2604a5b8caa27420ecc1d903b61e2a52bc9bb1bed1a5e2b68696949b29344b14821910620823b9ce2d0ee5059e0b4816703b91e963d2827694ab083c10981530a2125f6146836312fa29644b9499182d22642529c3f507e607822acc5591bc1294639c872d07d926ee4dd8dec932b2784039899493ab12cc4ea4a4f8f5e248a526c1db1075287e18a8a1e8e4f1d243638726879f0d941e789d8943f0e0c41d84b6808301041614a1b98ee16e2486c30b1435127e6f68def122637bc21c8615121a127a0d4ca1f0351292e0a784868ee735dc3b942f585ea12ca3b9cd8706520bcc3b98a4786f2360c6b68d7089af) (ReplayFast.packedGroup 6 0x1c20b9c4cf02e6255c05f834a94930c844c643bb877e29241dd49a798b2115c459cc61116508a614d83630f5e2672112cd0b14fa22c43cb8d270f12089468989b50451038607089f90d4e22fc53f494991de2be2497c5dd125d251e29d86850bbe1e644a3404f91de013a458cd43129122366a189a68bfb350c2fe48479a82269a2f7c88d0bdd1b5e4468d2c8817102c2f746d5881634b215ac2b518a11a2615a8c5280170ad400540b981723142342c0b918a514ee05c800a8a731a1429c45358d0a14ea299c685189d0bbe177853488870bbc29940e181c214d2159c1210d110ac615882b2857b0a3c22142518dae1b54128400f8532003a04cc019013106a60d482bc8c1f042430746e391822c5a2d3ca8913c905b60b68846893b169c4f3421b893a086a284c0e70a11153e3fd854e810f02fc043401180221b8a332c1cd0cc90aae06082aa81c7039c07146cb8fee22c234bc6cb0d2d2cae13581b8964b09c44834b239a16095a508c297099e2842344c1ad0c761a223f6c5970fd924be2ef892e928f28044a3492f925e251a54acc5908ae1782276c7b309d923be070853289db1474276425799060c3c595800b16462c942ef8c51188a095c3a58a9484af2e1407088ef04ad2cae05c82b50a66302c0708b850e9e1644399871e9653316422b8aee964f09ac1f34b2598b2002c22b85e09647002c62985de96430ad4622800b18a2177a58fc94f08c2248a58ec4a911912c6e4f2874f0759150612683688a0b166c236430d8a0a1502043c30d010d2c1e4f08375160d210e4f2895f10852c664ab8906962f1eb43e449cd825e2732518c9e5049a054c5184b15851a2432159c33505662332589c41d0cd6104a588c1d115412c3e44e8871161b0d8c14b834e82c71c240b14b0b93ca257c283828503c91ffe13e889d0ffd1e961cc84048a8315043d2497984de25e2584c29707092c1e4f080550f51021600a800d13d602122a5c9330a9514f64118a190a7a1492582c08f08f52b064f2895f04a104ce3358132899b011c07c4373854613341b9468d807e00f433f451b93c2146c3a7868c8e131c243ea4415882a27d24e5c9e7092e0e240e88ac090131ebc404887b10e916f64fa89cb131616f2017c02f03b91b8e00a86e283af075c4f586e384ca1b8a581c8ad09dd2c0614b84cf0825201e33c8806908f0e940984845908e2112544c5071512210a208c9c308212bfe5cd8b991046186447e425d926e09720d3c317090106960d381a495fb09ac0f04afb93320dfa302c5210c0925ce1b1828d12e52be64f28c090ae62bca497c6eb1401215642e885490df21bc4f2416182c20a922e6c5cd0a7517de4a8892e8b4f125c1c485a68bdf17bc2fb898b1a551df63be89e092d31e444b4432185de0c8257bcaf71071181644d860495ef09c43694af5898a132c4f843c7866212fc1e345e79322179a2eac40b0bf234ac21585d495e7304c4fc4aab8f160d8c11743a7874e37b23fcc8c507361fe2106c66f041922564e188950d4a0da21e3c89b078e0f52392c74f0e4923d647a8aab11e52bc63a5872095df319463d4a558d862952576c8ad08621b2216ec95105b928b632e8a2c904324dc49547398e722082384c1470fb91a7e0f2869f0ad21c223dbc9510f6d19960a586648b1715742c54aeb8f5e198a422c8450ff12ba6320868895cf1d3c16f468d8d1a278244fc9bd0eaa253444f4ae5842e0eba571c95113312b364a88922958f04fc12e4a9790462a1635d88eb0371256e4e185a68887106c2218412920f106c015841284c30984139458b8c0e21742c547e18ffa218a3d5c76301571b3c46180aa8eb3125c3f043c3892a09541378907078510ee3c889bd12b623ea1e0c39b087506063d5888f0fa905f60be81810ded09b613683c08e2727d43ac8d34819f033c38940418abe010214ec73112c21c720dfc749037d05be0b7829d0ec129a64e189628e271c4c001822503c125fe48b8a848107020c4bf4a6583a211ea118c6c70461298e07184611355295635d89cf037126ae4a784bf12510fd61fa876884b7074c12d486593ca25642834683835a1a0a430c86510c110ee211828f08750aae15589aa87230e941c1413383ba0e440994a3d93ca254414249b9885e106c492497b851a0e523acc9f50eb21f9469941978f5a065a30ac615137123fe47f88f312260efa007c011001e015c290897b0ec128de4e18452875b2794290895f07590fce14b88b48767143c2e8421b84360fcc1d9408b8946022a431ca6513cd1be64538271057d0ad615a8c1d0172099c5fa8a37183d1b26367886288bf1b2437c4099802a026215ec2bd08bd183e0738acc8683183c54b42d9868229520d4c2d903510aa60b982a893df27bc4f34801947a279a284c0eb0a11038e07280e285ef0bdc4f046978ff61a5a39fca6313cd11fe09188008893253c224441193ce104423f4393849a2b1a094c3930251130e39f84c2839f073c53448119022279a058c7fb01610cc63fd833095bf2b7c6be464386ba190a570c4cf052e29ea4d0c01d003206e23c4c023003e06e22a8c65d03ca1e243fc4281827a0a020dec55103790a0621682809337266c4d089f284d3048c1344adf90be35fa134c9e109b207942b382688eb71cec3ad4add93c20dd402a80668117022c0f440e3929e))) (q (ReplayFast.packedGroup 6 0x304c598824d00ae040418b830b062a0c4c64183d90106347c3e98375076a26a41c9859b08d9040624b8488810737746c78dcd1ada14fc6ad800b0d12177c68588ef162e17ac500840b085617fc3098bf514fe38b462c845703a2089c1da89c30952098c4778b17140231645fa8a7f092e01e41dd808303a2125c05b87ff01fe040c06880cb020207c443f84b304d61e92041cb6f0b0631844da8533183a1aec4118525000a020c5cc42638f1615dc2e489c30ffe363c29f8dcd1a1635b41b185b5101203fc26886df1376158447e82628b932dbc2c1845118c1160e62c84571ab6342c6b681d7129635d468989931a4e15e22c0c71d06f6165446085288a93344c45041d79a16259c4588b511a2504c655685c8819315243a589e1019226442c08315070620ec0eb814b026116063c88549138219c43a589e10b0223141cb839907121bfc4e845818a9203243a589e113220fe60eb8862819f37746ad8dcd1ada259c53e8d751b0e264c19489f51006349c3258d131bda37bc4a583f9122a033a2a4c0c90e62015c2a48581143e0a643b0859b0e3916063c88581072e231425b824d132219242bb8659013a160c0f182d88b03278454185ed151227a453445498a9203244c88a1f092e12222a4c9e10be617b44d483b4825f125c24440c982de04bc46280c90ee202c4294c94f117d14161a689df06c620a2064c12f118a05bc126894f12461eb43e580c9062e11dc234873106f618cc25c83a10a020dfc52140c98e621414398812f118a05bc3388a0d11d6253c49186950f961eb402b899d06ee0dc41b0824d06f60e840a98ab503a206ac064896311920df2282ca9d13c10df64e989a8825f0df418b812f0e861d343a5816f00ae103a228c9b5152e14ca207c0b1129e1e443b889c1097e1c4c49289231272230413d879f0a0a1144426889d16b90e1649c827a86fb04bc0b782bd8ce202c43a687430e62253c3c88771097e1c4c49289231272230413d879f0a0a0b4c44e845108121f82097c12f06161254244412f825e11b20d0c51d07a9051e59f8384825f356c52986951a1605bc6ff873100ae166c2c885970b2a06846c78d6d0a7e1a546058b67190616444f085950b36157c3988141028e050c09788250d861a1c31984bf057a0df41468973079e171a1becdcd17ea29fc62c88ef18262cc44da8c6116a22c5c5008d13114235d46c383291006002c34485df0bd6102c21585ff0c26347c69389f51ac235c46c183791ba238b42a441a1854214a4293837d0eba068418b840f05361f1c3e584bf040a18cc1c185810a1e19fc343891b031e0e842d9817913dd103e2ca8597163d06862cd855f1516103c14d87ad13be068424b83170911103e2ca8597163d0af644e83750d5905be267816f081e255c24b848882df0e3c20d80570ce20a5c580802b04e22da42fd82bd02de11b215ec38f057a0a5c20d8b01005617ec18a831704e22da4132894f08da1e4414b86950e62166c2c885970b2a1e7c4f0883d040a12e431982a90a02143c15c82a10d0e19fc1a78527031e247c44e875d0b66071c0b1416f8b361e7c0b789b293df0dfc0e388528bf711b4132859b0b220d344f082b90bf627ba5b4c7f70dc52d4e4da8b52945f26d45174a418dbe2902459cc4d11652d9e5c285f517052d960cb83d496c727ec4514b61897207924a2c94f099e1dc450988c10f5a248a475c3250e39228636b88b08fcb03844da85330f1223ac450450182861402389c9451266249a2bccd0b170a2fd44fa87131a6634d457f857905f21f9452a4819929e2062364c1d10d912d7e3128a7d10090a5614a841296bb27841c989fe941b0a6c4a789228fe7278405b8d130dae22c46ba8d870652200c3b38de506f218ac6c185d91ae237dc6b0878713ea1fcc5064b5b8b4a1c72307c6330c1d20264f0809b01fa10da266c01d003627841b380b709990ffe447880880bf23141ff842f09f1014e029805f01e5128e25183108efb1d3c3be45d38b2e1ccc28585d29327356c29f8d611325281e62c8457140d2d6626780da96af125c55d441f88ae107a5aac625100b35d440285d896a731845a8c45712952d3e17586608f1b1e3438445a18b420c125a6c82303711b5668986d4854f1254244420380ae0a9a077c203040e03ba39fc9e713d61cfa4a6c16b006d0af61c782bc8cbf197c0ef4009929a26f40044b4b864226344bb8d1f033a2bfc15b4b3d967a16d40b14833910a0d744194b499a2a14da4c7c1b91369111620e898e84eb111402a837504e92106420896a968f0a5c53c4b4588462c0250bca91131617f2396c5910e5a285a5a1c1e1066a2cde1b18b36968329fc4c648b194fa22c44c5c98b1a4d1fce4f083750fe52c9e20d8b4085c70b8c5934b4185c609ac161498193ca1d3c3c244c7845a131a1c3c387130122fe25f89228d4f23141c48a5a85df0bbc4fc86a7117e0c822dac89d0b6a29641a741a5834a279259fc78b05320a3459f838301c6073c4f044358d8e10d259fc2970f16253c100829b08c2248a59ec88f02c52cee4e184ab11f5208626788209673129c25482e482af079432e8156966f00e43304b35945e115c4a54b3393c22e0c3c08530966327e40db80e08ecf0c743b34b2f931a06dc29a42f58ace0bd2596c9a510690a9e02a82a6962f1a143cc4a899136) (q (ReplayFast.packedGroup 6 0x1ce6308b508083204401486d10d9e12fc4a7892308c21474289812703f627dc6e688c5124a10bc3c88ddd1bfe1b1c5b38695181623bc6098b311906251c58b8a011c5a279c62c871903a6093402b8d0b081614fc3388d8f00e6015c12680290d8e1b3c36884bf129e27dc492842f12462314230851d0d2a2d9c38c8c59190623bc6058c1316622c5c5008ddd128e342c20586711b1e14fc4f081271b9a1e446ff8e2d13ce1cc43e98375051a01044be8bf516de1fc42438713127206ec53f8451110a22040c889951ab631842158b511a2622843008613034a0cd4163826b068206ac07840739a3e259c03b8d5b085601f46b685ff0c2601cc59f821b096e2fd453f811312a61fcc5a887a518c209ac4c7407391de304c5988947162e2804685840b085635b42ff861312ce2784126873116de1fc424382271106072c53e8953013626540398a1d086d01f668f824d129e27dc492842f124619c46c7853f0abe27846e687911bba37fc71689e70e6206d425b8a1f020201f4131827d13f602dc082826504e509f64778c131662251c58b8a011a16102c215896716de1fc4441822712a629f43008613039501f62af89e10e622d8c2e88265016e077404e807d019610da0dac8ef18262cc44a38b171402342c205842b1a3e259c126894f13ee249421786711b1e14fc2af89e11b9a1e446ee8dff1c5a279c3988bf50e2624e453f827d03220af405b83630b6a04143ee8437036a06aa15ecbf514fe23bc6098b31128e2c5c5008d0b081610ac6ee8e2d18b22dbc2288c6116a2075c68986011a4e184c2bc8d611aee361c194876706f2360c6b68d7084fb347c6c7853f13c2174426480b70b6a086c6b687dd0bfe184c08984df058e2cdc57e427394d610da0e5cd6d16aa37bc24f843911ce072c0af8070844f23bc6098b31128e2c5c5008d0b081610ac1138a5f0c25089e68588ef18262cc458b8a0112ce007c08982270349098e4f0809b132a01cc19e8436844f14c457f8a7c822731641118225034901de4f089e70e6212542db835d04aa25d424184c50996270c25380770e62086c3f88487103a20543da899480ef1f4419d834904fa1ea43c58077015e0fd408984868437278405b88088357027c1ce8071038e27ca0d2c01b137618946b68804808312dc216828d0e6227844c88a1f04220e5c13284fb04e606ac01d8041059a07840a281a4842327842bb8b0703b906ee217802913ce0a342af893312721c64126873100ae0d7412a826f092a12c426981890356063c3aa85db0be617b413d85d3102a0e7a0d5c9e106ea2b744ca80b71145005e00b80150f160b3a0c3c9f51119060e4f38495147100a601489e682df0fcc50688b482630a5c50640c786ea2c52014c029018e2512081ca1311721b22063c0c702de09340cb89a50abe253c456873113ee284c3e5863906be074416c8aed0193027c4d440c7805205bc5b38695181623bc6098b310e6203242c080c711862832063c55f005212dc216879102de1a54126873100ae16042368417144e230c40c83a113c213e43e581531462264433e8103018e221419783630b8e09f41c981910c460e7403881c70d81031e4f08a5915aa0dc416082bf018e09940ee865904860274253843705b2025c57a4103830e060c0d540c98f223734605800b0d12177c6858b6711de2c5c2f58c591bfe35b43988bf514fe03244a78b5b149d03266c78a590e3a289c64185810fda38b42ca8a010c66230c40c84b90816140431b8a0d0f7a1f3c3e5846b054234d468f852b0a4e259c24c875d152217fc309837f019209bc1ae88690d0e063c2d981c71096214c0b082a5102e13da064cd5b14fa35d46c3832910061b846e883791b0635c46b089f51a4e344c5a889cb18c237744da8de5134218ac3c38ac880530324058802902de10c44a784bf13ed040653c8130819f195409840c9902209340b78029115a1e444a789a50abe1cc427c88d511c623e459d835f02a60744108408386ba0a341ab407b87d60eea031c9a1157900a601480b102de018c46286a70a51018e014874b0e9a1d0c0b7805700c60c5c2074063805205bc15e40298192020c462807b072e29843c8802902d2059c50f865914d2040c50f8659049a15dc04e82d903c60cca014c0830712032403d88c502de1cc45fa822706160c541c1847708d21e2c01480271906098c3388d8f1b9a35b429f8d5b0d2a302c0058b6711de304c59886890bbe342c58b85eb1402102c21585ff0c2629fc716894f18b237fc12684af0216254c080895313c6363c685897306c61e5468f834f019e0ddc63089b5183a307c0dc80630376086c43f80a482032dbc0808c61019e347c3e7892284c72a744f042278f220e5c338855f044e1a546058b6717ea29fc1c48e2d0f22253c1cb807b118a002c4778c1316621a242ef8d0b162e17ac62c86711b1e14fc6e68dff1ada09342bb82d3113a0dd41bb83711a3e320c50081d10816259c4b184a7135213d459d809f02a605ec572811b05b21e5c43f821903c62a4425a85ff0f162aac3098a7b16de033c63089b516561f92113c9e11506176c2f68a8914d2076432c80290a09040e4f085ed151104064da8a850a65020e04189e10bda17cc4d483b4810703240418169143e0fe2041c7910bea19c4064816f1bfe2d9c34a8c0b11de) (ReplayFast.packedGroup 6 0x2940c0837903b6027403f84cd03c2051409c879100da1b1c4e080710e061ae2036c3af0412023c22c84650775014e4f0824712fa0d8c397894f0f2207441a480cb14b2073c0a38053118a0e64232883b167e248c54d84af021607ec3ca87ad12c2137c39180290fad014e68589e112fa347c0658c83170a23bc5fa80e10d0a040c1a481470f3228044b38b23081635b452c81cf099613146ff88111bba125c0e88e2d0a76177c1238363016e14fc6c78dcd0906129c0298103092e074424189c3039e20443c8894f0e5e091c1b180b704de0234188885f02f226a4268809f0ff62b940d28255000e1f5c1ca82bf07ce0624097830280a7356c21585ff0c26052c44e837902f203d415782ad1a6629f46ba8d870652200c6f2862b0bb237dc1f889bb0ed2011c029806c829735b40e889e1048e347c29f8d8f1352052c04f885f099a2b943728332829735b40e88791129e27841238d1f016e14fc6c789a909a2027c3fd84cd15ca0ccc404821900ae0b640a587d4834b18dc0a589b882f30d8c1bc8a9b053626e4202414b8f6611820a3ca59039e204424b81d10f22253c05b86c7046227043b882730e061d34380838b13a20af44dc8713118a10644d48889153627cc09a88fe819727840e8897d0f22253c1238363016e032c0a58399072e2cfc0a3819106f201343ca8469043612bc26f81790fad052e5c288ef17ea038406589e11ada040c1a48dff1022125c0e8897d0f22253c1238d1f1a1602dc6c782a70906069c6ad89c3190606d40f88207029604d41dd81f90d0a1e645008ddd1c5a14ec2ef853f1b9a26ec1998631034a088c57288fb11ea098c04f837f04bd081e4f0897d0f22091c1b180b7167e051c1bc804d0f2a1f5c36f821b0de907e600f8021108107c64f080ff01a3011c3ff40cb93c220444be8791129e0d8c05b89c10ee20e2c06588c507320e5c59f817b067a0642065c9e112fa1e4405b87710716125c0e8894f090607e4103849703a20d8c4f080b7036a1f5444e837901ee2cfc06580d1026a07c21a4c0b702522842096c94f124604b43ea420b873e027c105400991321d44004433d8ffa2cf200bc299002d0a9605b8991028d060625b82a503b9040e0c0819707b21ecc4b0836313ce253c1a489e1016e0a6c1bc833d048e1cc438e879f0c7224fc0a987310abe2694081835f147e0df21ecc181129e27da027c04f13f10e864a8892a873b1cbc54e438b85361e441b184bf06f21aba19ec6c706790e1621586008303060426789e6830305c40c089e1070a1b3c0718b64870b1cbc0c08a9d13c10de644785b48303279c05a829706c605c405b81790f220de41c1894f040a0e1436881810b6a12fc3ea4385816a0e0c102819706f50de64158b4686af0e2c5544349832e2b6c3d989f686832e1410e8b4a867b1cc42af81970e3a1ae422f879e854f279c18582a6867708b433743339b9a17ac20589670856275c6e6895313762d7a150c9f505421052197c00b152908563ec85c083770c1c4fa40738886304c10a8531037601ca184c64d150d0c1e57f827684271aec361821285cb0b9433042e9908e262c44642d79736187c5cc42cf915a0e32166c95913ed0af649c892485270a4c15242a1970a0a8200bc0170e7d0a9601e842d04ca066a150caff0a5d09f668a8d27082909ce3948ab0843b31bc10e8c6c8047008c010895284c7045c08e8942845f048c09289428037006400d8952844f342c2a4421595660bba109c8db0371078e2b185530a99072e1948e2d0cb5037606e834e838f253c4d841c382d62d120c9c38912ae064a0dac1d1000e12ac24e4193887a106c5804191967e08ba0bcc00709560e241da416197ea1aec5a0415f82be171a0a1c5bd1ac105066098b30825f05e451d400793ce1cc400386d10052165439040078e6200a40038127099e253c25f871f0b2e118449140979322064203ecc5916a5001e03e8097129e157c01487310ade27043c889e1036a23043d687f716d2064c4e8817b0ea60c1c13881e50282050c0e3859b025e058c44e889905a6058449681c30e0a1bec42680070709071e01489fe836b025c3c889c1129e00a44c480e7061104be146897d06ea27644e64097836a165c2308097025e04245b482710a52058614b838f163104be0da85970052258435c4105873e13442754097836a1e444a7859708c216444f0859b0abe01f439882d3113a0dd40828097021204bc1c78528820b1c2414d84e513be273204bc1b50b2e25843cf8c8308c21644716859b020a01f402b83a10c1e054c60582a10a56126404b8dff071e125c2444097970a23bc6098b310c6608144f082d306ea347c1bb8371113a356c6c7873103a2025a07cc99117e9025e29f8b8511de27841238d6d1a1637744b184a71352027c1528161042603e410f84f7012e085c4a989a51516078c43f8dcd098206943c58ded07e20e9c10a417b8f22253c47d817b053d06ee29981b7136906d60148a8e83570a341748b36834b2c5c4a38a010ba9041639881050da216540148720832312dc3d481dc820b279c082859113c2165c230807d00521cc45708529024f1b3c391411395fe27d2082c73100521c7a03ec0290b322a3a020c9b5134d00a60148041052e279c26781d3071e04a443189570706241c0fd827116d2258203bc1c705ad))))) (q (q (q (ReplayFast.packedGroup 6 0x266404880950ae624dc277850705360dfc53d8d5b085617fc0ce8b8503d231145b7843f189a110c05c86eb134e347c685896718b2318422b80af0a7e2dbc2218c45017210fc3758207189a269c18d82b3085617fc22b8c590ee6358464181c083d32fd4274419d91362c6c4358a62815f089c53e8a1b15fe173204ac9e10b220252048cc4516de10fc626844301721bac4d38d1f00b6342c4b389e512be22b44cc8a0b1b1e37fc6b6820706360acc62c8c6113ce115c29f8c090e9e27845c28c8312960f542ff84ef053629ec6ad822701221dcc1908d6103822fd204ac9e513c21d3c4f089e512be0b241f04091988a313462c8c6108ae347c4a584b1044a3584300877280d727845c187810b99016e4f382a100b602c41c78497006a27944ac841b0cae27043c88a6d08c20b741f58387077609c409f8b6904a21b6a02dc2a113ce125c338805b1b9a363c6b68b6f0296356c4f2806b0ae62fd41c781d10906270c26787e112b2320c6858ddd0a7e110c62280b9087e1bac1038c4d134e0c6c159842b0bfe184c62c8c6108ae3024190898d1436089c36c83290f6218a43c889e50962281c6b08d710f4637443ab8de106fa37cc1578ded064625fc0ce85c080d7279c24b867100b61e444f2838f03a2120c4e18447099e122418a831309521f84246814b052e2564373813d16261114030897f015e112413880a7089a1b8c04a879f048a07b40a981f503fa0a7c03581e90e82248404883a9139d07b611d813d052e133c0e8849701ea04cc2bb82ab13c612cc0f689f085430a84058881100690ede5008227043a252a01ac9e5006a29b423042a18ce2363c6ff8d6d1a3e31145b7843f189a110c05c86eb134e316463084571906252c256820706360acc1ea88111bba14fc6e68c0913ca342c6898d270542373468f8c4516de10fc626844301721bac4d38c5918c2115c641894b095a081c18d82b307aa17fc30989e501160f241db42a197ea15cc1e48b8505422d2c1ec8d6305b50ede5c281c0811710b409e88111bba279c0e884971b9a0f6436c832904ea1ec46e886290f4607c46b882411ac207546ad8421050209bc6fb88c501160edc6f7816f0a0513a6190898d1436344c1138d27054216221f0c9e50a42038c44d8b1b09d20d141f044fb93ce29ec18580870532060a27bca6d130d13962ab8148899b2fd42b98a48899309f46b043a98efe292c34d434193ca25642d3407b892e0e2403d419d9a3e06741a088551285022e6f688bd07520864045401793ce005c53d44b593ca27843a7859113ce0b7c25a87910cba074426783db0ff21a2a1eec3dd01e913062c8874f0969070668f8d0b087e3134630894b1a26349c60489e513ea070457f8530896b159c30386048963347c622827d0ae6281a255c3d3050d05560aa85d0893f24dc495449989160a9223bc5250a6911ae28f816c85130a5c144445f8a7e1e8a228c62308cd10fe2218af8887b1a243cc433386521ec430087a30c2637443148de11bf20cca19ecdff067910c6320893702ad105e6fb8d61115e0df2207ca5515e506de0db82ee880b37fc21044019bee118a1bec46306f90ffe4c68b4d165d0df60ed837c87f3053c34143f590f21cf42be43f39bba1ec21ecc82f05d10f564178a16836723f445e81b284eb373413a43af8e120dfa1cac31305510bee3a682fa806319c4018431d9ac20b6e12f86131ae209cc19487b10c5207c412081d515be0b6a13ac2750eae10840ea831d04810e2e319867e836f06dc579433383e20cca1bec1d505d90de66b8826309b5013e07081b7009d06ce3128a7d03650d2631283290f4d072e2ff86d90c26072a19ec1f11bee0cce176842103a906ce0f886d9048206cc0ea431d887e0c4631482a507a2377216dc7a3084237443ab42bd9ba209d2159cd0b08150abe3168df4855b0c7431342a59006189a13ac8031bcd09ce6bb8d8884bf35d430142559aea3622118c53b0bc108262ee85e0840f14ec2ef400b8016177a0f8ce2d0b89076e71685ca83ab38b420041b5912a2792029c06900a50686230865e833f16641ff4189824a0aca0c0c77d13c105e614682748133003404c416d8b2e202a0a5cb5913cd040e047853881eb07540b640cb8f661422047c2ef0a6500c601889e680a703d4404889d15a100c60188053099e032c1468363099e0e743678331129e1e4404788c1029501b644d89a8806300c41b1828d00da0c4c0818205070619dc3ca82d5069d040e0818053006205c41b1828d00da0cc44a78791029623045b489ab04e210bc15f80330f4a0e0a0a5c331097e226c06c81a1007e2d3c3ef406d80620d8c1a880bb017a20ec24b84888063014c018838f019500c602983630f22226c198814b0ffa0c5417a8179031200f40c0803100da19820c4c05302961ff444d879105ea05e41b188110662067c20d8189040a0e0c3ca806d0ae1067e065805283130cc40718461129e226c397889f07aa12fc5b4878d0f061ab413881e503360f9c31d817b007e1fa44d686870d6e2afa0bcc10300a60cc40718461129e0a6c14b8b3f1252081421783d516d209c43d2414b83a2218a0a3c709033e0792065c33101c61184047c39d0d9e14a2036c94f00ae0b6c3eb86ab097e1fbc5b040538206278405b8363048e014c25b803d085a264452e82a5167e) (ReplayFast.packedGroup 6 0x118452d8528833f016c2b7873313c2067c46088c30f3e207a0cfc9e704a202c44e0879106260c540cf83170e66253c09889d114b605ec0a98529097e0e3c4ab81630b0e241c11a82a906670ae41a74251929e279c24b848110da09441c78a4e82c722741ba816284a3279c24b8481072e094405889c10f22253c4f3848110da0b4c47d86a702f622741ba84bf15ae1ab438484fc85432dbc2218c4501722ca41018a010636102c2158d6d18b2377402d8dcd022a152412f82db0c26358413cc45718b231141778c4d18c2252c68989e1170a09e429b89770a6a208c50c821c81232dbc5c18091165d0a2e22b8c59188a0a2c29a8a77054106760ce82a0863b1644399860885bf090c41d4279970a27d420a802315fe0a2c16e40dd8ffe0ae406e896a82272fd45c2811304f10b766228c5908ae0b720b0cbf516de058423b42dd87fe25da166c4cf071e1222164c42707720efc05383ef03c1040e6228bf502060b2210ecd6d1b9a2b7c10e40db9b9a377406d42c988ae252a151c6c30c8903be6ee8dcd0c262b7c07742a1988a27d420a80230372281a13cc9f5082a008c1178a5514dd036e6b080da821f1ccc40f410d9bda37bc1f889bb07ee04340874115988a2e1408a425193ce02fc06089eb100108d64f3859b017e030420483831001087636c89bb069104560708c4d18c208744a5408b95fa04ec2a383ba80b720444f283c900b62e144f080170a86342c5b78443188a080c05c843f0dd617ac6418a010816279c11a825108ae313462c8c611296344c36b8a9113ca37fc6ee8c091b9a15cc14680af1ab619c429f8a7d1b1e18043098d6d011627d429b8a070a622e6c5cc88230c3206ca057c42d04de021c3218a3480b7005c2a18d0b190608d41288457188a2dbc21f8c4d18b231844a58d13015e25dc29b89f5088602e43758a010dae223410185eb08162a446ff8ddd1b9a19c46c78279046a279400b805b1bba279c12885431a162dbc2218c45040602e421f86eb0bd6320c500840b08ae313462c8c611296344c36b8a9113c2074405789770a6e27d444686711b1e1314265828d0ae62fd45c28dff092e30246e68087018e030441d84831ada129c16d8d63056e208c08a84250e2d09e66ad8d611ada0b6a13ac79f0e3d094627b89e4846b016c26789e6840702e410341fd97362e64292862108a107b66ee8dcd044e0c720e4cd6305d20b6a0c5c0570ac903be6e682271a261b64693832904ea1ec46e886290f4607c46b882411ac207544fa84210036295a06dcd710a7e29cc199406b8ace0f9202dc06b00b6036a050c36f069d016e02d859113ca1d3c399871e80b7070403589e7071e016c24b819f0911016e0358453002e1ccc02d89e50cae1d244f0837512a2080c077859b103d016e00b85431b9a363c6ad8b6f0886311405c843f0dd6320c500892f189a27942b98c0901422fd41908b350bde10ac29f8d6d0bfe184c22b8ddd170a31645038d1511421b6419487b10c52342c6ee8dcd0a6e062c6ee8dcd16de14dc4fa8d611ae21e8c6e88de10eae0df46f982af1bde0c8c48b891500b617020c5c9f51bda105a050c06b13c2279c1c786e7088a029c00b89e7071e125c0e88453091212340508061062a0e3c15181c9095204f424b823b03da07f40c5823516721e8433041f594321494002884083d325d41dd842f158d01ae03581c1016200d2035c1f5188a2dbc21f8c4d088602e437589a7040e0c6c22b8c5918c207a40358a1b0bde342c68986d7142e27844f28dff002e1d3c2c882df13ce07446b689e5038225446ee84570a7e0a9c1ed88c50de6094444987f50e1d09464f385431b9a363c5158ac5190610e44bb81cb0a6e27d417441f5988a2dbc21f8c4d088602e437589a7040e0c6c22b8c5918c207a40358a1b0bde342c68986d7142e07046ff89e51ab622c46e6853f13c235b43a7859105be07d43388d8e83eb37740e584c1087107a6338853f13ca07045b78443188a02e421f86eb189a269c00b854312a2316422b8dff1b9a363c27d8d5b1ada2dbc22180b9087e1bac103831b1a16102c21585ff1bba313463089e51906252c689854903961dcc6f68def1ac2245c48a89f50a4a14dc4bb85cd170a1d3c260878483830fa44f3419d940e14da087c10f13e102be60484cd13c901ae5b7806a812b143c1f1409196de2cca02dc525056d01464ee81e4802f016c4f389e5012202c400b84cf059a24ec25f401793ca014404885bf00b61c5453a83cd0e92279c3388017012a0e6c057409580b602440588094815f0dfc4f28a7503a209e430b88970d6a079444088830ad2213c4d789bf0e0e12aa028c05b13ca0244057819d084629d44f3839b099e135424e806100a20f74580419d83a2279a028c3cd01621d240cb829700c20c4c1c1857703f601443b040af8122016c4f28197059a1ecc4fe4095832e27944ac87490f2222b432b89c115821afc35e82510afe1d94469865d12ba1f2c56b40919022279c02d8091099e0b3a048c6710122016c4f380af13ca002402d819701221e444af84c3012902be57084b4812b22b439989e703a2114c1c789c316761f8422388d711b21e7c350885d0cd102466b689e512be2dbc2218c45017210fc3758207189a269c18d82b318b231844f384570a7e016c68f8c091bfe282c4568d0b1b1e)) (q (ReplayFast.packedGroup 6 0x7c412081d5084237dc6f683fb05421e5c5fa89f5096e00444c88d270422347a002cdef11e61a4c60581b7189a31844a58d130dae285c2ff86130c4a07c412081d5084237dc3d883290db215241748d5b05022fd40898321000a14da001c9e7009a133c02d894f149e363c04a854b026218dc5c289e116de110c62282031a16320c18780b9033e2ca4500840b1bfe115c62c8ddd092e373429f8d6d000605ec4e189ad137a120c085847907320e5c057400380b6279c4a7819f009a133c31b81311ada14fc3c88a4f1b1e27841238b8516de110c62282031a16320c18780b9165228042058dff1bba125c6e680ef00b6279c4a7819f009a132c26284cf0c6e04c46b6853f12461ecc5278d8f012a152c4f08247170a2dbc2218c450406342c641830f01722ca4500840b1bfe115c62c87331bba37340488399072e119408584af01b62dbc2218c4504060c3c05c8b291402102c22b8c5913ce016c6e6811700060b5c36185d703c2013c1358c4d077a318409f813d129602cc5fa8d1318160a2c15b86d7142e072206dc0db135a26f423c80ae81b70dfc02d89e1048e12bc4f38399072e15dc6b6853f0f22363c5c2894f1bba37345b788f102a613ac12181f500e2213c41d889d068a264448684470206356c605811a812335b429f879113ce016c3d9813113c2091c685845718b2377424b8dcd188a2dbc2218483138613d40a980db06fe03741a28447181606dc6268c611296046c6ad816f012103766ee8d6d13ce016c24b848309ea054c06d89c30f2227841238b8516de110c62282031a160c3c05c8b291402102c22b8c590362213444c87cd0f76027c0fe8d1f1a6a0b64027896704323134548871718c217fc6ad80dc81df23dc59d81530906042c257824303ea0e641cb883b13222fd40818d130dae285c14585ff05d2184c07780f9043900164bb82dd000a058207cc8b51ab502be0278c4d18c2252c68986d7142e17fc30980ef1ab605bc057821d17ea0a2c17440ef88863114101830f01722ca4500840b08ae31645c2804f189a31844a58d130dae285c4f08ddd1b9a152407782db1a3e358410880f90515046e2218c4504060c3c05c8b291402102c68986d7142e17fc3098b8513c2152436c82db065235843d8862903e209040ea84211bee37b41f88787022200644d08531033903764a580ee81b7016c4f08247170a2dbc2218c450406342c18780b916522804205845718b2279c24b8dcd022e000c16b804f189a31844a58d130dae285c2ff86130122356c0fc81b281231c5c13689d4809b279c24b804d09da024446284610332120a048c04d063a067c44d879113ce036c18b82f508720c2c6ad805b113e16443c086711b1e14fc6b6845716de110c62280b9165231646ee8dcd0406037451b89ad1bfe02444f380db00b6067c026831d062e037451b8dff11361e4417a84390616356c3388d8f0a7e35b422b8b6f0886311405c8b2918b237746e6820314ba2fd41778c4d134e318418d8d0b081610ac0e585491906252a048cb83009e31344d3831b012a02442a5860c81232dbc5c1804f189a31840c08c0b0122342c08d41998ad601b208dca1b033104060ef84bf0f0503760bd873481b7279c026889f11360c742768791129e125c242886d059a29a427a8b3b00da05ec2b3870f03ca0d140bb8095121e06bc484889b0c1a21843968466812b24e427c404d93ce016c0cf86711b1e14fc6b68b6f0886311405c8b2918b21ccc6ee8dcd0406278427d8d5b02020c541898a5d17ea0bbc62689a70636013406d811d024210e4685840b0856037448e8129012a0aa206ecdff03961524641811481b7279c24b804d118a120c4e18b6f0886311405c819f1652080c02d89e1020229745fa82ef189a269c18d8c5918c219c427d8d5b1b1e14fc3c88d6d08ae253c6ee8dcd01ba37fc685840b085617fc3098c831296152413c80da81bb23141898315062e0a5c4ab8921130604a4154890702c60304199404d8202067c3998d0b009a067c4f3805b0ce2278427d8d5b020229745fa8317048e2e146c78d6d0e660e3c2348dff0a9613e4257810b127203744d689bd08f2320c1a440dd8f22253c478836f09d6046a026cdcd13ce016c3388d8f0a7e35b44f084fb1ab62dbc2218c4501722ca41018a5d17ea0bbc62689a70636102c21585ff0c2604c462c8c610f22115c6ee84970906270c27a8153009a278402d8235190604a46ff82a0809b320c4a5854904a20c4c18a831713c2091c4ab898302520aa448382ab009a09ac06e42519bfe09e406d411b913201c2080c19f13ce016c33889e109f6356c1238b851b1e14fc3c88d6d08ae2dbc2218c4501722ca462c8733129e125c1018481090a21b41668a6907320e5c27a84a9094e2cec0988dff02f608d40a98d0b133a1dec1a585eb06c2347c44e89a902361ccc10085950aae1fec3c582510201046e04f852902362b9416c84470f4220b40fa8219181601d42fc804f0a6210ac6268041165e17fc6308a1b01dd0d265b78443188a02e459482ef189a269c101831b08ae3164630894b0bde10ac29a89771a2a22841a480da86df1e444a788f102f623ec0a984eb00e2213c444885d10b60dfc2eb80030a1a11cc42086810d0e09ac21789c88693342c14542518a1a06c20cfc9e7033e133c08785970b2a) (q (ReplayFast.packedGroup 6 0x16442ca8b8508c235b415d80c914ba057449b825d134a065c45d876f02fa0452064c2fb0b2a35b42c88b850b360f8460583cd03fa091c6418d8f05a60324169889d0f22253c2af873113220f6414d84bf13be12e41f1837f070213445268a8a819322740ae84610abe1cc44d2819712c2077c31c81d106be258c06482d885771b3c15d415d97ea05721f1c9cd136d0bee23686cf0da21184294415d9a1637341978b6f088606dc58b8a01037614fc6ad893d0c260c8468f80b302ba152439b87890d761b643cb82fa81470ca405143e187c21ecc23543e187c216542308acd097e101a1f0c3e11186101a1f0c3e10da2118416543e18e621c721ecc791096e179c44e87d51022001a0fec9e503fa1ecc23541fd93ca0f642ca84610596101a051cdcd16de0b343d887a3062235c40f882ed03aa08746f7878703fa268400d853101450f760cb83df0f3d0f664f283d907ba1b442308acc87bb1cc438e43d98f5a124a1eac7310e3a0a7436786d107a3230416543cd929e27842c88245079a16e44088006879b278407187ad15b509164f08b1b04890f2644086c0877b1b2c0ef43b9951a0a9a0b7c16f139a16c21d4c89d079d0e6e58d84be870f1e4422384be84e70bcc139408f9a3e2dbc22182ef0d0a0acc2fc8a0115fe023a1becd1f03f2342c39b433d865235c417987a30c4a282419e422183f2080c39b82fd060208844a5436f88e22792136c951115a127a108c1870422184c312853f04d909ce139836e86f712fc4b4406b93c2181c03541439692050a1b7cdcd048502ce62c8b6f036e01f4059807286ab136c03987368147028c26d41f58a7e07d2031cb6f1b9a0b343d887a3062235c40f884db05da2d240ea827700c60872183cb6f05d20c1c26d420787020dfc57b41d796de37346c785490db20ca416687a31ae2136c5a4827717362e644118619117a0a940f882ed03aa20441aa415d9a1637345b784430d0a081c58b8a01037624f43098d1f18b20c8403e88a503ae1cdc36c832902ba0b321b0c529097e24021acc791113226f442441618a1a27343af816084bb190412e435587e608721a4c7370db20ca416687b10f460c446b881f109b60bb400d81d50f0e087217dc32909b60bea199c94104850c3636c8d7106521e8c121c2bd062207c4121824085f735c43d182cc85d3347c26442cd9b9a0b3216ec7111222161216dc92b124e1ee423042cd857a0c440f882ed0487075410e824307a2377436e42a18bd20a82155c4ff14e20a12150c5e5073d0a2e4a88521032e139a140cd8f148e282213ecdf3046902be41380ae84f30a342e78ac506ca0d5212fca7d04bd09ce504862903e209040ea848b043909b636c81f106520964120425f8c4a1b640f8832905da09663d8821d03a909466b8827306521ec424c81f105da07544e2821c835306a41868d1504b106de22181b7087d05064a488ef0281076e6fc81da848737e420242359bf2118a119cdf703b508766fb840483e337fc0f842119522097a101ca910bfd07e62fe85fe83eb17f4300408f811e148a0f6c9b50a4507a62de888c81171b1c045410188c204020c8c3630321068641381a083970b344f341c992720fd204cc021013106ee18d82b28367280449782b2836319ac1e0419f899e24ec1c688b714261e7c3688961151e12fc014816c833b269435840af815e077a0c2c7330b2213b44138af083031e2429e417f90ae2224440866c82df053444841618c3615120aec7a31ae235840dd85bc822724dc4d28112825f1ddc596411b897e05b208ac5ad0d6903be39d80ee8227157c14189ed0701028614683590141043e37c883482071cec43340ef8d52143457440dd91320bea06dc64f138224144a788ad0ec902ce3c486bb0a7901be30e806e815f194422540a380fa1cda037c27b00dd024644581de8117270432b87490d3d021e4af879113321934462841115a501be2018836809f2174027405b93c2224c2bd404f8aba20c2026c13d092e01bc04586b28007279c0e88002800b164408740039022279c0268a59000613b4002841903321182002c9e7009a133c02d894f149e363c04a84f90a96248c098863716de110c62282031a16320c18780b9033e2ca4500840b08ae316400183c9181606dc6268c611296344c36b8a170e66164438f87550e8e289c6ff889b04f635b443584bf02ee0a7c4d680770c1a220424382330a1e19f433a87bf100e2fd460f8d1f1ab60c84503827d03d9000e5b78443188a080c4f3804d099e016c4a78d0b19060c3c05c819f165228042058dff098a132c52c845718b21ccc6ee8dcd170a19c43c8853f0006363c46288c1118610643cf837b1ada270c38f800513ce35b446286711b1e14fc3c88d0b18b21ccc4a78ddd092e37345b7804f023a04bc485891702fe0eec09e8bf5030a07a434381151272356c285811b08c2302c567815c809f279c02d88c50ce2363c29f8b8513c2342c22b8c59092e31145b7804f118a1e4424b826f06ba021c048873301961434230815d103a11d2048c37f02ba11840d281fb12ea1e9446681dd122a07943c5821f0145013e6ad8091022a252c5fa8c61027a31341dd8a93009d02466e68d6d16de110c6228203061e02e45948a010816344c36b8a170bfe184c4f08ddd13ce016c2a486d905b60ca46b087b10c52) (ReplayFast.packedGroup 6 0x5762b6810082ab356c2a487371ab61b6412a837908f9053621f8c0913ca14c42b988a4828b242c11e41399b9a250c21c825e824f252460489e517ea15cc53f88a4823714fc539402397ea099c1138a7d1296008c117840f0d3904562868154808317e42058023045e2954020410f89b20ecc1bf810e805f00bc154410d9a3e12b41be41098abe166c3cf89d9033902ce5c28c0b16de2fd419080b313c9031e6ad82e91ae2117a051c59912aa1bc43b5409783aa1e8c13f8400812b122c6e6400b801606dc3444073945e2d4200dc01b000622b41c6403b865209ca014cd8f06520bcc15681f105da075410e8a0910223772012c11704d1006e33889e7003600942cb859508c21dc4294402580361cc440f401b803601cc2c889e10b36031c2ca859708c2253c15d8025034a1e4401d8247092a09bc185835d0e6202540398025003616444f0859b018e00ec2c889e1132216542cb8461129e0aec0d28791092a09bc185835d0e621c8c098892300522b5416384bf113a12e43eb8303028a04e404b846508de0b7a04bc3c31676074414840958a9614a41678095110e18cc3918131097200a456a82c710d2227434387d7031e1fa41818077119a01c4232846f09d501ce01d8a8f005211b436886cf02361cc403988c1053901ce4a7871d1442248a012c073004a006c039835d061609bc2f1828d05aa0b12012c01b054e2314137835d06160d442f1828d0e62253c16a8661058e143c012842f0cfe060c494863309b901ce00d830b129e01cc53d829b03b21254436892280e7006c4f080e3129e0ee43d68ada8077279401d88c311821e7c2888aa480772b3420387b30f5a1e7c1ea401b8e62006c01d8597103d018e00980bf0bcd0156250857507d900ee00d80b10ee21184294401b8e62006c2cb871f007600a43d9816c8077006c2cb89e50a21006e00d853f1ab6320c6c7873116de110c03983750146230c36781090b22166c5c2806314b2132c2628127049a053402a8a2515ba0e4c6b6810d012e2a7c01d8bf5080e221c1778d0b18162c5c4a38321140202cc2058549127a1b64194832d033e373415281f10482075410e87b10f2220643e688a91095025e03184cb00e61314084859b00361cc42c880a30d9e0dd46c78c83051a049c126814d144a2b7408680551ada0e4c1e78b850972230c29f8d5b16de110c08a8b0700aa0dd414683cf0abe10b44c8894f012e24ac13288df146904565fa8115080e221c1778d0b1b9a302c58b894706422804059840b0a9224f436c861306520a940f8824103aa08743d8879110321f34454884880772c1c02a8375051a0f3c461855f085a26444a78097107624ac13082650076078409c86d310622384008414d918627942034063803601cc1ba828d0212166c1e78591170a028c25c88c3040a150c62c853f1ab6320c6c78b6f088625b46b6814d048e179c56e8bf5080e0bbc6858c0b162e251c1908a010166102c2a4893d0db20ca4196811500c606040eb414d9186279420341158abe269412e88bb029a0e02084c0a302120a72051c0a31182041c29440a392c2284a031c53f1ab62dbc22180a3061e06dc58b8a01081624f46c78dcd0c260c842a18c590166075c2a481b90db205e41948ddd00c5032642c852c8147316422b823080e71cc44f0833108c201cc198894f097e248a039c6cf1539006e39881fd0036165c3d9871f005205b200dc1151b9a363c6ad853f07c2302c1978b6f088606dc58b8c83140206ec1e681fd019216445c28d1f00e6342c4b384cb098a079c1c2861318b235b436c832904861e8c6b88225102237743d8831103e209040ea821d1bda0fc43c3811100360d52039c1151b9a03242c88b850b3601cc1a284b90ff611843fe83e118160cbc5b78443036e2c5c6418a01037607f41e68791129e347c29f855f1ab6363c39882d31ada227449e815d0c2602544088d0b1bba001c4b387d712f6079c4ef83e3014626f421d892b00e206bc33e815f03c90456064859b00e60d1410287fb08c21fdc4b08a9f079a07f41238791129e157c39889a50c720d7c0e88aed05b2270c59d809f013a01c43c5889d079e20c4468892a8193032403940a396de06dc36c80a281931fdc39889610e3901ce6418b6f08860f8460581b7162e28041e681fd048e347c29f8d5b1b1e05f42c88595170a11840c68dcd022a0f340fe8247019205f40c68dcd0b2a118413d8d6d103212e46418b6f08860f8460581b7162e280468f8d0b12ce07f41e68595034a16445c2832f0376091c62c853f0abe356c6c7893d0c26221c0a981e70db20ca412187a31ae208941bf80731a6a1e5c3dd821709a2082a039c4db0e6e01cc5cd853d0b5604e410b820703a211943e1427b8b2a1184294411597ea14a41908d0b097202cc11387371ada0cbc5b78443036e2c5c50081bb070a184c08a86d90f120ca43cb8332844b31645b7826305ae0d520f3cb6f088606dc58b8a0118b2089c53e8aff00e504561978b6f088606dc58b8a01037624f43098d1f1a16259c62c832100fa089439b8114831b253c2ca84610576157c39889a5032e079c3cf8723126224d431c81d106be1bdc57682d9031a270c04f884f06b209ea0bec17d0d9e1b44230852882fb1cc438e4115860e0c32064c3e1181607f41e6894f0abe320c6c7873105f6)))) (q (q (ReplayFast.packedGroup 6 0x106c11183c5147a0a0c27f850f049a247c02b8b270b1a019c07981e104e20162037c1e513da0584286816f126624e42e3875100dd012639881b50abe067c00d89e70ce2133c02a838f144601244f0809312a21c740e9828f0f2228dc35986e70de21f844bf8271025e1b8c1bf80cb0925024e024873113ce006c1c784cf01261c7203ec01b071e2dbc03e85311046286424b813d04761b9c164811080ef10e42868149090e220c4408614809306d400d89e70ce2133c02a817119062dbc21f8c09033e1cc4393843d14021c7c126871d0d9e110c4a38c59144627841ba8b851ada37342af853f1ab6363c5fa81270ae6033c2f78d0b127a152430986d9065201dc0908117024621742928277028635c43d182bd062201240e08ddc8093278400d841b051e1b740ae878700921554078809f146e213a03bc6711b1e279c0cf801b00aa35b40da853f099e05c46418b6f087e30243988727087a28045118b85024e356c2af8d0b0a921b641948dcd0886251c2f7893d0c261c7436789e1019e1c7c3a887450da2316403b8ded1bde10e448989ed0792052203bc0a317ea2e1460481c10ae625443a28b6f028609dc5cd8b9905ae144425f81010c4611842fb8aa303ca24e403b817a81470a946b887a3057a057436e81c11bb901560da855f033e006c4f38671099e1cc414783df134a0424385805510ba028c211810f0392006c26787e1025f006c26788a7106a2674083c27100c2241a051c1b500aa217400d828f13ce19c4267819f07be04242af87310206041c067812f092501560cf801b051e279c33884cf036a0f7c084873103721c7418289e10392024c4f38671033e06d40dc801b051e133c1ef81090e620c144f083750e3e1d443a2870b115a25442af8ae3014605241b28883079e267402a80c1017e0c4c47c81530265024e04983c08393006c26783a3074a04b20dcc8ad134a1cc440687150861042632a8591062e27841ba8108836b067c00d89e70ce20c2c0dc419f803627940b8410f8246045c09089e10c0e043c28d834480d7006c2198ae114562274035405b93c21d3c02d415182a22a62096c01b051e1dec55b80610059047e4f0859115cd044e08183bc820f278400d81710b22279420d8106819f006c1478317068a142c06741078abe1cec4f386110b161ba409181170242006c147874f021e0c5c13c40a3934a279c00d828f03ca0dfc44b8779062e2592041c30b0105009609080248127018412d408b84661b74089406993ce022c0498069025a0c2c0e4409392fa079c4f04069825a0c5c1c7808b051e1cbc01889e5086a02ac4a8836314b20c2c049803113ca04b4185841b01160a3c1b18317071e041c0cf845b014600c44f285a113c204b41a38339062e2544045821f023e03f403480f3049a015c54788710369028e26982710145067e0968a5908a5024e4be89e10e9e0aac1ce830507fa060c0e8859b161e1e3c460837f091a0dcc050870f05ea0e7c15089c31302027c34c820d09060d6c3c1877509d6124448f883501260b9c377868c811700c44f2808b033d05e60bc89e4833f02ac0cf85970b2a25ba0cfc46d0a221b444b74179963605e20c5c2b518b210f40d981fc82f30cc43b1415d8466044e13e81d6812f08cc6b880970481022e04582f104e22da401889e501561e7c2888aa4811700c404589e506621eaa045c9e71a162c8c641803118122fd413389e50ae62bcc3448b8514fe07b4500840b025a0c5c3388d8f14b20c2c6b68d5b0a7e24f40898dcd0c26022c096867113c202dc52c8181161a00c418b879113ca00243978453146e134436f833f10b6215c5858745033d022e29f8d6d13ca02ac3c88179068216fc53689c101160dfc0ae884c82f327942b98c0917ea099c5798a7f0d1207b45008d1f024e1cdc2a486d906520b343d18d7109b6098c4088178818f356c1338af30d1229fc0f68a011a16152436c83291a3e09dc06382bd062220446ee86dd03b609040ea827d046a37b46f782af122e0fec10a8322822704b418583170062279445d872f0225047e08f811713c203f403480f3049a062a096c0310ce20d8c096828d12e2279451189e083cf00c451189e4825b00c44f281e7025a2c6c3a78a8f07fa16741e8412d8062279410b8131118204b42888aa4842f00c44f281e7025a19c44f080b706c60d4c44e879112a21cbc055871d0da20d82096c12d13ce2cfc102813111821e7a096c67113c202dc0f3836306a6227401889e50f2202ac2ca812c833f1b04141819e825b12fc096420b92b214841e341fd927a1a7430983b70c4a1b640f8832904b209020f3c9e70062279433881e7099e2d1c18289e083cf0a5c1b1859b069a133c4f341c98062079c4f28a8f0e8a1fd44a8872f0156072438e86d105b624cc567855f10f626144cf835683cf00c44f285a510e62b320ebc1d50481041e1ef87b701ca041c2d18aa483730cdc57089c682fb37342f7893d02f905e66ee8178833f25641bf88590a32067c3eb4181913a223c58640959ab6280418d82b3127a089c36c832905e626344bb818105d2025419e41138b86044a0cfc11707f106764f281ad0f0a0dbc12684ea831f18bc330418d911e1b320c1c9e50d521452093cc59024e2d420c0cd5b1402089c174825082fb184c0bccdcd044e0d220afc5a7119d) (q (ReplayFast.packedGroup 6 0xc4f281d112be005c3ce855109ae26b43e287c109e20f4c2a08104804f0dd4399801b052e00040018655133a0d2c44280c1017e2abc25d8b3b04a500964f2873312be000400b800313c2164444d84c10e4a2c6c48183cb09ae056c3df86cb0121001e000800303a2006c00383db0d16021c46283a3074a1544041805b00d5002e00580b11382000400188ad0f22253c0cb8a5b038e03744c4879f019628b42ae80488017009c012800b003626441c880408017000400181970e6624dc01a800100060094013800b003622b44a789370c7a1e4418a8313062e0a5c017812300a228dc0948a410aee0ea2024c00100061ccc49b850b0e7212842e840418cca0e0a01ac79b0c6a1b12017c24700020744001801b006a19740f2802f1676225c1d28a02806b00040e880030cba07945228048805b000400184d70d6a079427887e31335009e4a789e111361e440008003115a006c18e8025062e28dc52040258036003e24b81ca8017006c5708001000620aa003c01b0b3616641444001800e00040e040078036133c4f3400193ce00040138791003616542cb800713ca257c1c78461004a001c0008595006a006c3388297190627941c7859b1ada003c2af8791113a0c944b683cf00160184483827116d220e43cf883f088d009651b849703a2114c0bd8387034e0ebc268400b801e000401389e507ba37343388d8f0a7e356c5b78c09001610fc21e8a01037624f43098c590b222e142cb859517ea049c2b980ab018e04045cd85250b520f12003c0010b2a006c0138791000e253c012889d0faa247c25f8497005a072a012c01b071e19c401280010b360a5c192834f12ae0c4c18a890704e20ae45b48a0f055100b61028731004a006c189831514ba0aa4287838a804b00042c889e0801f279c000859b0ce2006c26782888003279c00d84cf0382006c013873100b20004033824513ca157c33884cf052e14440558345071e00b40078791022a1a6a007c00f10ba078c09781df1516041c5b4400f9ada016429f86711b1e00044f28041004e091428880ab068a00b40318dcd1bba2dbc604800b088610fc58b8c83140206ec6ad8c590abe1cc46858025070a1b6419482f30f620c44004807702ba1b743d18d710036106c1c7857302f22e144af84cf052e0154037864d147a1a942c7863b05ba01e400d84cf004e347c4d18a8b1036018418984db001e196439b835b095201f203cc12f10ae1b040c4850f00f2018448382710eda20cc44182c1159e19e40a240798036125c0e5406f8002279428880ab068a1cc40f281010da21c7202ac00113ca02ac288895f09fe01540f2406380360e3c4af855f0ce20a5c4d28937115a04bc0778afa805b35b402080590a7e2dbc0008c090016110c21f8b17004e320c50081bb1ab631646858025070a27942b98179170a37743388d8f1a3e2fd40938737060e046c19482f3005a37343d88311018e35c45cd8b9910461e8c30c88bd011500b600089e50a2202ac1a2873100ce065c089802d0371010600089e50e622a02012cd1f1402259c4f2895f16de29f41db822f15fe05345c284c113010006408801b0ce20a5c2678041004a02ac0138511041627841a28009129e0e3c003855f0e621e4403387d50fb62274444811500aa018c0f1800103bd018e0d681e50c9a0a0c31d82dd150e1d143604055868a1cc408086d10e39010633880411322006c14b838f099e05ac4838027129e001c39887910c8e019c50280628083001c02a89e0804b01643988d0b17ea2dbc60581b7001619c401280271b9a001c6ee853f1ab6363c68f806f19060154033830f170a05b4047804113821a5c4ff84610e020a7a020c0b318b210f402087371402048410f8123044e14941c286131ada031c0aa89a10f120ca44dd87970f62189426d80968083009c68f8b6f181606dc21e8bf5064201642af87311a16002c2f5804118b201bc4a78ddd0a7e356c3388d8f0f22320c02a8a01170a02cc4b38737044e07d430980670faa226403b80790c4a1aec183811b06521ec40ae86dd0f4635b46b840799bba14fc6ad86711b1e250c26d811b06521ec4188815d0dba1e8c6b68d70800300045b481731649019e3d6806680df01544f04025803600940b58027032e253c0038671099e1cc43c8805513c2264403387d5113a018c25d81c30c8e00aa033c7b311b90156013894f00aa16e2012c197115a253c4d280070abe006c33884cf0e620a5c0818641126e258437b835f0eb61e6c31e850f02ae1c34012854f02ca091c0ef84f303a20b64102899d013a0e52012c9e11136009202cc01b0616133c20640558e62009c07187ad11b9012647c8b3b118d00b64b081bc804f279c00d828f0ce2133c0cf855f071e288c4f083750092166c32a85950b2e0f3c4b68313062a009c4a88061025a06c42308907005a0814138865902661e7c50a87c902a6256c0ca402793ce19c400d84cf051e012432a831300aa0e3c0cf81b5144627841ba859b12da0f3c1a7841b0abe01640908117043e11fc5198207094a09c4158890700f22adc01382c280b319c44f3819f003606d42678171144627841ba828f0092166c4b683cf0e62157c4a880ab0f3e03240d6806f0092067c4f386710036133c0b88731144627841ba828f0b3602ac3cf878f0b2a165c230895112da) (ReplayFast.packedGroup 6 0x254400d89c30f2200241c387fb0332278405b85b5135213440ad815910ae216c38d871d0d261a543958919038a1f5a01cc48300be00b424b81d109060e641cb8677118a0d8c4088b110f2216d401c8363005a125c58881d101f6080441d80330f2a066c1d8847b0432137c3eb86950e6609d201cc1df0ca623e401c874f0d2a27843eb810b09be00fa01cc039008e1a3c29089e100c220ec4c887330d7216bc0ba8686808f1f5c3518077035e0c0c0d6821f007d00e6399871e8007279c03d802d03a2024424b801b0ce2363c4088ddd04da37345888c831a16347c6228c5908ae08244a88acb1372120c00184a9094e2fd46b682670a7e1e4c3c880b913c22e145948247016e00ac07080530376259c043895304061cdc30981870db20ca401d87b100d601a426d83f11376356c01c80ff008e0234345808b01aa016a037c363035600b424b8b1103a20b8c0408b43096608dc11f8a6500b2024c25484a7167201f41f3879504ca01ba049c49703a2120c04c883b0762203a048c9e7003602444f0867112f902464f380910e9e230c460859f0e3e1cca048cacd07420a6c217801b005a1d3c04087410b221c7a040c2e30356004203dc9e701021eb400d83630f660a6c048865712a215bc4e0879113c202dc2da86af08c2068405789890eca04fc03d40918f5e1d241eb8aeb15b2230438f81bf0cf6276a03ccd5b00f1023e4a98210809b102c36a873703d207e4026408b811a0dac06b40719bba01c2032c06513c1021e62c841e809b184c01bc8ab00d1009e4dc87a4802f023424d81d1064e0cac18c84810522037c06981ea802307445ab4003800608e4013813d0022074400b8167151a00dc026400f932219941c14007801e27944af80e501ce1e442b38a8913ce28a400388e9099e0b2a00ac10513cd004e0098015062a064203fc36d00fd00960128002810b0aac4f240678832279a005c00b00910186033804880a32cfc024c0510035010618b89e6800f0744003800b01d6039407380d90a3a27943a7836912be28a400781170242010407380e511d226ac33a40418cea039c07284bf03a201244628497034e1cd2007c9e512be0394073800f008212fc51488e90cc5010600789e71386133c229403f80c2063a007c9e501d60394073874f001e006c25f80d906c600fc44d89690ec601041758660801f279c28e89e512be1d3c27080e701ca226c007869109c60dea007c7fd001d020e04087ad0f6627f2040c08108d627f2040c9591182248a03fc429047e092a03ec0c5046e08fc17240718f6201a631281f1043a07541204063862e279a021cc0b13ca00b4590400d981627940168c45056900060348000801719c44f3838f13ce002c1898317099e00343c8806300fa01a4170829706c6125c20d8a37076a2a8403888530dbe12a442c885f098e01641c18677009e010c4f3838303f6027c4a784cf130215ac4ab857108c20a540d182d88087278405a86e506ce2c2c0f0824d00861ffa005c9e7099e002a031c79113ce133c03e829706c6018c2b786af001a278405b8b47069e0c5c03f83171382253c3c880b509760e0c10284bf02c6036c24b841b032604d422083be80ff16fc03f406381ba166403187f50f5e27941a085bf10ea1d240c6887910ee1c6c4d783d30dfa0a1a005c00b13cd01fe4f2895f1382057a03ec89b097a060203cc4db00d501de0908125061101be1c1807f03b901ae6b6853f11c9005e016849703a20e3c0018239083a005c09e894d026d019e18a81ce80cb167c46581de801b0144006801301762c22031c9e7001e279c4478957062a0c4c1a38343099e0e3c20d87af08261e4433980570c7e260a030c26b05f20f9a02dc9e103d61da41b880f280b3073455c40558032007c010806480a3133c003404f86c607743c58033014900d6217803480932564494404185360a343334035851a0b8a018c3b1057d0096012813b077500ae22b8c59188a23bc05c8b29005500be37581b2805b00c4000402b81c222ca013c497010900960408b048007000400140178dce029c22240078382001a005c38f10c5001e0008003115a002c4f28001002e000c0128027000e146408e811702fe257c3c8801b005600b410280f5032e00240a9879f11ee164c52881508057002c4f28001002e000c0128027000e047408b817f12be1e4400d82970caa065c3388009019607244ce8253110a270c59d844714a213940ef4007800e000400181d100360a5c456867115c607241bf802f062e0c4c18a802d158603d4015815304e20a7c35084a512b500be00386710392000400188ad15c607441ba801b08461e4414b8655133a0d2c129831f110a030405f89c309ea1ad42a8844702a61fec1a2804f01ea12fc138855b10fa0b44161402d803601844cb402793ca000400b80070006278408f859111361304290874f07961974305856b115a0024571828b07362114095802c800f074400d868b000e0e8c1d28083023d00965b784430002311405c8c83001610fc49786eb1402000c4f28a7508ae316434e894b0bde257c3c880170a8630246ee848b17ea1c542b980071ab614fc1138385004a22b4338800915c624dc6c787391ada1b6419482f30c4a009c18b802f024613042928b850352342c26d82b71ae20a042e087a30ab20572017c37f0002))) (q (ReplayFast.packedGroup 6 0x84c0398014801f0124005856f13c202dc1b188ad0f22253c3388937160616ec14d89ab0b6a1aba003c811000e1314005853f002e356c6b680190086320c0068001165228040dd893d13ca004c0e88c451a3e19c46c780091bba342c0078087044e1cdc36c803b00d6136c0088459091e006a008c00912a6000401282ce801f0064605801303a205043998b851706164424b871f090617c40364007801614fc00b8d5b1ada00640218c83001a00045948a01037624f44f2801303a2347c3388d8f00120124003800b0a7e005c6ad8d6d0032010c641800d00022ca450081bb127a302c4f2801303a2311468f86711b1e0024024800f0db2122c014806b0fc220441da849710c62a844e1831512a6253c456879102f623ec26d8d0b0072235c46c873717ea1a84043885d0021001e6e687e110220ed424b8aa10c2637744e189530f22342c4b38a7d0db20ca400387b1003a01a444d86ed1179006e17e830112a60924257400f9906006400680011652280462c8c0b13ca004c22b80171ab6311468f800b0092089c043894f0282342c5818b8312ce08a400780228033002c0014015801614fc6b680171ab6000462286711b1e320c01786eb127a28043098227006d004e46281d1001619c40248003129e279460583630026296426584c508ca00540a08923170a2e0c09887ad016e01840c2883b06a61e54074833a802b004c22e84c5099601241b188c5000200544f08061073218dc41d878b00661e5415f822d0762299200acd1f0016342c6418001188a000c00686eb1402259c017801308ba01241b1894f118a074400b8d5b0ce2363c00488211b9a04c402f8389154237744a98a7d002a184c00c80690f620ca408d84db0e6e15bc0434019874e01744dd40138092002c1b18c831a16000c021830f001a302c4a7800103a2115c00b8d5b188a347c3388d8f0012004c00d801f17ea0e2441d8399072e298455080191bba0a643ca81911ada15bc5c1889b09be018c29f879118b22ca4015814114fe1f5c17a80870a2e084c04a817c803f002c02486710026000c4f28a610071006e00089e10033012405b867100260d8c41d8a6100fe0a640198795069e0ddc1168a65075600c2005c1d10015005e024826f03a2052c00486710032132c26282cf002e0a6c0138050802f012424a8001162207441b5808d0616128c00b80a9015a08b40f08a65116a0bfc1d581eb094e120a00bc049092a0004588826f166e0f9c0f0842500be005a00cc30b054e258c0098399072e119455540158a7e0e12008c26701c22bcc1518b8480130024008808313c9004600a80091022006c4f080b713821e444a7801b13c203f404d824701ee014c44e87b30f5a1abc4c4400993ce00f45fa8015170a038400d89e101fa099c29f802100322c5c04d8c831402251c3388d8f016e00244f28c0b005a0bdc12380f714fe31140088d1f1ada083c1b883771022021c11b823f13e2113c6ee8075059e281c6858dcd0099005600289e70002125c00189e5043e006c408821900b21ccc5328051002a10bc037809301c6270c4a781990f22226c23084f502f6051c25f8177153900560008219092e006c02c805103a2093c5328015047e08dc04483630042007c3468661008210941d58483094e12a40f580cd00da04644094041803600040018219092e01640288a6513ca01bc04980e30332118427c403d8002006c11c8021003200444f3401583a20152003cdcd038226ec0384003800600244f0800713ce2c6c4a8886f0a421d3c0c1808503a20dfc3c8889b068a115403284d110a20bd447487ad0ea60672004c26d0ce2002429f8d6d0536363c4f38c83003602dc6e68003181201ec62c8d0b000225f40ec8051188a347c3c98399026a115c24b8811056a2e14012848308f62bbc6ee8949043207dc0f98a01010e00bc4a98967021a1cdc30981870db20ca43d88069137603fc0258437113a015c4bd400980f609b44f388111bba018424b81d11b1e320c00d80b71b9a000c6048c5912a2342c000836312fa095c6228d1f056a35b4594853f00121e442da8a010816259c0208a59099613141a9803d000625443a783ad10de240c07180ed03060d141bf8014807b2e144a4869d010e088439b80450e12210c43286a90a321fac47687b30ca609343a287d70cc20d1400a814f0fce00f442d86c1154d0116309853f1ada006c4f380011622011400189510036048427f82850872015c126821b011d01163cb8045030e1fec36c81a5065200ec3d8806b00d2136c07c8786808b14fc6b6801b00022c441bf879709a2061c24186d900be20ec01d897900f1010668589e7003625f468f8c8300f6000c6048001188a0ad45948a0112ce095c2058363016e16d43c8853f1ada09b44088ddd1b1e37344a8834d13c60d3c53d804106ee356c49e8613008a25245c2874f12060bd40c18138808b279c00d807f00f6000c6048001188a0ad45948a011a3e342c12b81d11b9a021c0c5817d1bda37bc227811703de175a01fc28d06c6004c03f81d1107620041da8383095201641158b1d0cc2028406280c30eb100e601681d1047212dc5338293085a013c02880bd02d2011455d401d803a278412380b706ce0342001c09113ce01ec0e889510036125c40883630ce2000c14d87ad0f6600e414d809113ce) (q (ReplayFast.packedGroup 2 0x1240058671000e25f44f0828d06c600240e88b11066a000c3ca89e5168601bc01a8425007e13e40d28a590332019a003c001188a002c3388009190601240e880130032302c00680070022001c00740119b9a204424b8ddd090615bc3c881ff13c22e1409a813d06c602dc0a0805117ea16d453f8ad7117a) (ReplayFast.packedGroup 0 0x13ce0124003867112fa27840028001092e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404088000a090000800240020000000000000200840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404088000a090000800240020000000000000200840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404088000a090000800240020000000000000200840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 101, 157, 170, 173, 187, 204, 207, 213, 215, 231, 235, 242, 250] 0x404088000a090000800240020000000000000200840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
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
    exact (j6.mp hpred)
