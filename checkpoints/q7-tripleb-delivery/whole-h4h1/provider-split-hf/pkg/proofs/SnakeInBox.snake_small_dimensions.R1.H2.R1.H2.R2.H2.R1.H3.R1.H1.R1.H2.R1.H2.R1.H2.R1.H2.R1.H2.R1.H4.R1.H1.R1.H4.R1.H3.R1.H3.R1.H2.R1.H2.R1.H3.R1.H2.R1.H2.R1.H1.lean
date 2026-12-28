import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c718a7)) (.fork (leaf 0x20220438861) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb6565234)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1da3446688d)) (.fork (leaf 0xce18c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722d44a835) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc6d8623e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x111197) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbf57723a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a432849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021f43d875) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1d239c728e3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10218428821) (leaf 0xce595242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0xd219422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43582d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1422744c821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c53867)) (.fork (leaf 0x13224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba56d236)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1161f5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d638c5586b)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xca58d240)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1141df)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc59833) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2744888d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10815d) (leaf 0xc357f23c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x112a23)) (.fork (leaf 0x14227c4781f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc31833) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744a815) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f89d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb8569236)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3346284d)) (.fork (leaf 0xee19c23827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e434859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa34c62855)) (.fork (leaf 0x10616f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc8589310)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644b889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc35867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc157b2f4)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021f43a85d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431843) (leaf 0x122894)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1cc32835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1d239434865)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234467851)) (.fork (leaf 0xfa1b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5702e)) (.fork (leaf 0x1822844e821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbd5732e4)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c436851) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x121812)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xee1bc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62ec59893) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1322240c809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10e1e9)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc4d82302)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x109147) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca31452865)) (.fork (leaf 0x2022043e879) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb4561234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x123896)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1101c7)) (.fork (leaf 0xd219431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427849) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x11b806)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ea2d452895) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1111d3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc758730c)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466851)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x19623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc05792f0)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xf61d439833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12e25449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcf597242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d439835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xee1cc33863)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234467891)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1c22844e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbc5712e0)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11318f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcb58f240)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1a433847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc59893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x18620c21803)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x115195) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc56831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x18624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb956b236)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1422744d88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021e42c839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc598a7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x10a16f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x120890)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xf21dc39867) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762dc59893) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11e88c)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c6588f)) (.fork (leaf 0x102169) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239462865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61dc39833) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a625c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd159b244)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x14e29451883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11e23445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11d80a)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da39471865)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xcd593242)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xee19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x106a0b) (leaf 0x13583a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b4758ab)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11f88e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x2022043c861) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb5563234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd4da2246)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d1c7)) (.fork (leaf 0xda1a432863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220438841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x10f1d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc758723e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x114197) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a432829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d86d) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3ac728e3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c69897)) (.fork (leaf 0xf61d439863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e27c4c897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1822844e891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbbd702de)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c437851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x11218f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcad8e240)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219c23827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722844c889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10914b) (leaf 0x14620c11803)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2844f81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c6786f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x14624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8d6a236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba1540e815)) (.fork (leaf 0x15229c52889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x120810)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1a433827) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22644b889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e32c6384f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021f43683d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61dc39863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd0d9a244)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac2682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1922a444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a432849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1b235c6a8d3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c434851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x121892)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2e45a835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x15222414809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1101e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f80e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e25c4781f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb4d62234)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39833) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda19426845)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd45a1246)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1111c7)) (.fork (leaf 0xda19431845) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xba16c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f89d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x14622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb7d68236)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ea2d44a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b2354698c5)) (.fork (leaf 0x10116f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc7d8830e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d63346588b)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c6785f)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1de3ac738e3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x122814)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61cc35863)) (.fork (leaf 0x10e1b1) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c436869) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ce1a433827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12222408809)) (.fork (leaf 0x10e1a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2444788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x101147) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043f871) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11a804)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0xda1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238460881)) (.fork (leaf 0x1c22844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1d639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c658ab)) (.fork (leaf 0x10d18f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc9d8c240)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1101df)) (.fork (leaf 0xf21dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10215d) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a626c49883) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x104139) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x15629c51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11d88a)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21c434865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x104a07) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1422741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcdd94242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b875) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722d452835) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3b47586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc658523e)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d239c718c7)) (.fork (leaf 0x2022043c841) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa25449815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26a4766433f920a24240cb433d88ae04fc20f433b8bf6199219bcf171e3228fc54f433595361ed4397879486671ddc556433192a2253c0c3432f99ba33ca15fc6c1057d056e0af815b0cc50cb62328aaa86572a640dd8aeb051d0ca64cb8b5113350c9e78081bd1e050c967658ecd136626d40cb43239c223892190ce85035e3a1a18ecf2306390c7e28c850283930724796431d83923caa18dc9a313422ab218cc50715ea13fa18bc94d14c61b044c943158c7617ca182cecb08b23b32180c85116aa213a0e4cf2703923ca2172c7390e6e061a162c8b905890b7639a8733030d0ae636482b885b71e9c31f866485a705540c342c5916e061a0ddc1bb15310b0e443888915590b0639782bf94c61d5a15cc72f05350ad62818aa085671f644284297852e0a440c242b18832108403a845503290a6e5328756851f06d454c428d92aa255c0c3428b911622140cb428987ce1422143c10902160652142c8ad1162061a141c2fb06020652140cf491eb1083e1078d8884ff083c6c3427d841e361213dc20f1b0509e61078d80839f073c6504277839e327a13ac1cf193909be0e78c9a84d7073c64c41d983b2324a12fc1d9192109560ec8c8e84a70764646425183b2322a0f1c1e318e909360f18c728497078c638424783c631ba121c1e318d908fe0058c64847b07d4608423b83ea303a11cc1f5181908de0fa8c0a846b04b45f741ef83de2f7a119c1ef17b907c60f88bd083ef07c45e741df978207dc0ef8bb2844707dc5d740919522024210fc27105d908766cd8d9d04e5083e6be80011afd08260d88a9883fb27fc54c805683e725644ad818683db2f9c5f481eb8c122a7a0f1cc69034a31aa0eccc870d9232220e8cc7715ce31e20e7cc950356325a0e6c645153503be62a8c5315be30aa075c0eb187d002e0058c4f187e04bc00581e703ea313c0778c011822308c00581f5025a313c0778c51186e30e46158c1f181e07f45ff412f982a2b7460b40ef987e2fdc5698bf88017082407781f51826079c60281f317ea07bc5f2812f039e07440ec81e3039a002c7ab8f5516e9002e0058b82839b07345c841e383d62e6a0ecc1e3175107460ec8bb8839f073c5e4412f83da2f5a077c1f503ce04b40f781f1184e30a460a8c17182230046018bf717e22f7c5e880ef03be07445d88bb3175a2e840978b9e81df2f040778bba841307d40f3812d187630f461581fb1846304460181fd97de2f9c5668be883f730ac60a8ad9182d07de0fb8b9d033e2e7a0fbc1d1174107d660381a91811079e09681f317e504b60fa81f703ce077c0e88bc3178a2ef45d88bb3175a2e840968b9e83ef07c45e941f583de2f820f9c1f303e207b45ea41f383de2f8a0f8cbcb00062f320f7cbd903462f6a0f6c1cf03ce2f1a0e7c1d9039e2eda0ecc1e303b22e9a0f1c1eb03c62e620f5c1eb03da3d547a98b7283db002c5c041eb839a2e3a0f3c1cf03be2ed20e7c1d9039e2e920ecc1e303b22e5a0f1c1e303ce3d4c7a88b7083cf002c5bf41e3839a2e320efc1cf03a22e8a0e7c1d9039e2e520ecc1d903be3d447a78b6e83bf002c5be41d9839a2e2a0e8c1cf172607440ec8f4d1e962daa0ecc00b16f107460e68b86839f073c0e88f4f1e9a2db20e8c00b16f5073e5c481cd952a2e12005ca9116ed00260048b210015072e0048b1f001507260048b1d001506f60048b1b001506be0048b0f0015001e0048af7001500160028abd000d06ae0028abb000d06a60028ab9000d000e0028ab7000d00060008ab5000506960008ab30005068e0008ab10005067e0008aaf0005065e54b8a931551065654a8a91154d061e5498a97154906165488a95154506060058a89001105fe53c800a82fb205c003417b901e001a0bcc80d000d05d6404800682d31f4400141678f9a000a0b2c7c50005058e36c800682c318dc003415f8c66001a0aec631000d056e317800682b318b400341578c56001a0aac5ef0005054e2f6800282a317a4001414f8bc6001a0a3c5e1000d04ce2ef80068263169c001412f8b3e000a096c59d000504ae003859b000904a600385990009049e00385970009049600385950009048e003859300090456001858f0001044e001858d00010446001858b000103e60018589000103de0018585000103d6004857f001503ce004857d001503b62b9800881d315bc00440e58a9a002206dc54b001103662a480088197150c00440b3899e0022058c3df001102be1ee8008815b0f5c00440ab851a0012054c28b0009029e1448004814b0a1c00240a3850a0012050c2830009027e1408004811f09fc002408d84fa0012045c27b0009022611e8000810b08dc004408382d2001203fc167000901de0b2800480eb058c002407382c20012037c15b000901b60ac800480d704cc000406981620012033c0af00090196056800480c702ac00240618152001202fc0a700090176052800480b3028c002404d81420012022c09f0009010e0398000808301bc002403f80da0012016c06b000900ae033800480530194002402780c60012012c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11de1378dd4841f353410744759a9e083a239cd231a7111c66928d3a88db33ec687446b99fa3442005c00b19d5117e0058ce888b7310c12841df88b6077c60e445b983230c211ecf31047909de797823c84bf3cc479a424d9e5e3cd205dc0bb19a507de05d8cd0801702ec0058cd483df07dc65c40bb88b6093413b825f017607bc641445b83ee32f222cc1f7197508f6799823c83933c940e443379e2a0cda225cf13066d0f4e78883d288933c3c1e943279dd60c9a1d7cee9064d0e7e772839e84ff3b8413f427d9cea09f213dce7304f50c867388321075e39fa190c3211d19111671584419c2e10fe703843d9be60ede6ee83b5843a371a137cd9904dd09566cb825484a7365412943b19b22091a10ec00707620ed46c7821d1b3d0ed61da8dac87630ec46dd420f9abe083a11bcd5d046d08ce6ad823284f3355c1114007887609e40038d55076e3592003c0071ae510ee69f84399a5610ce68a84319a0210be678842b99b60e96663826b848632ca128cc5903d9090e1d683a504d6094463d8c5704850e961d28ca6875b31041d5cc191859016e5d6805a85032eac02d423d850208f41d58f3e847b08f47a3428185020eb41d58f3c875b08f47a24327864e3bfc1d68ef4864f0c9c784439f873e3bf41d68ef2873f0c9c783427f84fe3bec1d68ef084ff0c9c782427d84fa0ebc741427d86423a4213dc27b075e3a0213dc3211d1d09d613a83af1cf909d61908e8a84df09bc13a821d1b4d09d61da8db484df0ec46e1425584aa09bc10e8da484df0ed46d9425587623702129c25304aa08746d14255876a36c2129c3b11b7d091e1238253043a3682129c3b51b5d091e1d88dbc841f083c12383b71ad9091e0038d7a846f09fc11b83b71ad508de0038d78846709f411983b71ad108ce0038d76844709ec11183b71acd088e0038d7483ef07dc13a80bb18fe09520fbc3a5195507b60f6826f04a6091c63e41ed874a32a202dc237073e07b411981f70446016a11ac5190a5608d21bdc82907860e1a1a4ce3d1c7e0dec1a4438b8fe60e2a214c1a30bee17ca1aac1a30bfe17ca03cc1a3010201e20bcc1a302f10d1e4d089a306aa0d1a19dc64106750c560d18314884f0d4c568834c884b0284054841c88230634571818e880f140c550440589fe2a821fdc50715410fe600087d28397072c2b643f18f2a2a6a120c00104810fbe46d8a9e87d706bc49c4135834a04d21f1c1af07c5067e0d18078805f067c01741b7836e2a620b5c1ab02d506f60de84dc836706cc54c4071800601c21f0c1cb15010f7e5138aa08013002454243dd943e2a821e8ca251541092e5108aa08473140455041f1834617ca097c0090ae902ee12580bb18ba03bc6298c5518be1a2c61f8c43185e07c460a81cd182d02ee1e88239187e04bc1e880bb03e230c460c8237073e07b411981f700b6088c5d58ac1175904be6158c2f025e07c205dcc150176305a155ca9b167a1e52151c2a3055606121edcaa114c61cbc1bc43d9818603040c243d78f46181c334409183d602421eaccd70e1a336202dc05b177d08e611c8c46866f0cdc78e43d3866e3c6a1e8c239189107b60f68bea873f0e7c5fd43cf953e1f8c48a88d887532a7c1d487e311bd0f1e77b8a011df10f160a08083040d0c0e6f783031be10f06693876b1a510ef671e88f51c7d0ee669387711a510ede6b181f51ac10e6e6f7888d1be10d264808aac86330e1c56b8390847f0a2c1cd8196837306e454c423b871a2c1c1c34235944a22bc54f42318c3a0a6a0fdc4b502e212320faca9b04621eec54c41e786322a820f1c03303150766099814f109d074637a86f7030d073e1a48e28825b207c4f38858820b1b043b2875a81d703fc568810481cf37bc1888df0801707441db81cf03b207bc64281e3047608d4005812d03ce07d46328c5318ce30540fd80e7182e31543258be881cf2fbc60180eb182a314c0738bf681d730445ff8c0f184a30dc0758c4a846b08d460f823f01de30ca11dc23f01de08ec61b8c4d0016319a1dbc3a5195d07466608cbf076e074465843b783de320412f8277049b0e9465641ef849a0edc11c8c4d03de08ec61c43b798c608e46238c3f18c231545708c52847307bc61a8c3303f607c60ef8c1a83df077c11a8c2083bf08e41db83b903de07c402d81de877307b45f643b7873e2ff202dcbbb00b62ef2003cd6f000e35c21dacda9000a36aa1d8cdb7055236e21d7ce79079e39da1d6ceed13de3bba19bc3371e32146c78b4337866e2a821d5cf3903963cea11ecf4100123d0a11dc235184a08f41cf81e7180108d611d83ab03da08d21d5c39f17fd0e966518a9b0df1086e693821b1a510e7e5fb809d17f106d66298c550d2e1a440cb41b19bd237f46f78df1161901b654c81b100da06d21cec1a903290e6e3ef8858872b24444858aac8727000414c824904810e2e4d9899c87033b2c22f8ecc86ff24241be4179916a17ec2f9417582f205d41beca9f06fa2d7446e437d91ae2a7a1bdce3d1c7e241c54f43799542287c5ae8a2686ef011402c820286eb01a4031820286e71414550408f8696023c1a74371928a251c0c3435f8d0a065a1aec13d037e06421adc45508ae06521acc8a11156065a1abc8d9153d0d56349869515590d1e4d389a3134226940cb868d06871a3c55643419d96)) (q (ReplayFast.packedGroup 6 0xda40ca45db815a2aaa2ecc003032d175e3fd83f883732a640db8ac50371175609b85d3844a0802186c30d1555174654d81f50e5e141a169c93d14c228aa016c02d0052063a155c2ab07e207d40dd417d81fe013407d41318262059c169414790b2051c0be819683bb246c1c841d599ae33640ea81dd03290d7e341835e840b080403982048b9f04340878aaa8b9b02ac0ca445588aa093c20b45cb80ca017c0ff45919532052c0df81b68aeb06ac0cb4545921e246455643c7878e15d2140c3c70b220a046ff8e0f1bf215120f7c145198a2a6465881c703de3334670453f878e14fa24bc591092d09d6140859104e909fe1e3827e864316441904459828a116213cc53d04f1001e0a2853d00b6001c6f242538a7a094a1d6c14500b60eb46a342558a7a095223bc53d08ed07de0a281f68b9305140f7424380b6051412140bb828a02ea10ec1450a7a016c10e443d80b6051429e843c874b051402d83a48757051402d83aa848f016c29e8145048d088e02d81450a7a088c70445c780b605141d68d40866f051402d833684d7051402d826a84a3051402d825081df051402d80ee88db002c236446b801611aa1d7c3c7075d0c9e1e3832688970f1c225439f878e0e7a24ec28109391266140849884f7164413d427d8b22399413e45c585023a722e1c2811d3d17063208643030d16fe3f28a9e8b7b190432181f28057062c01581908b7706541ad824f083516e63fc85588b6f22cc45a81868b5b0d8c2d5c0a3032916a601d822509a50dae69382191a510d8e1b1836b15550a6614c829f0309169e550872f14ca0f7228dc72f0a35169662a868b18a5168e54d833516710bf617e82ff15551686141826305ed167e6ed8dfd1bfe16761818de30b3737146e64599850216447518ddb1b9e378c6ff8e0f1c4238d47258e5f04f63a7c75785951d563a741908e5b1c8e38c470e8e0d0b2f37e46fd83031b8a10ea2cac3c71d8a15cc257844b073e164e0e48449063a163a0efc7b50e5a077a22fc9e713bd002e0a2845f0016071c661400b83ee002a140ce9312a63a520a2cc77028a31e202dc05b0b6a0a0229ec53d153d1646734891b1ccd163e79b823c8b1b050c0c5458b9bb6378a26bc1bf09ad1626531894d145505ee0bd899a8b0f09c41dd835280a7014c2c2c033005d01260188049005d160e258848c8ad3279c2b4458190ae21642da89ef03150c5630b83148aff00d4017407b812e01ea0bdc17b132515f6152857b87760c622bcc07f032915167068e231c6a15122a7c54f10b115de18381948aeb3b14257853f0ae73b5c76c83051d6e3afa15ec7d707f107b669387751a51077e30b875681df077c07781ec85770aec15e818a8ae337346f141c799ae071c66c436f9c7a0dbc71f456f832a133401b818c8adb3aac75f456b8ef2065a12bca9f0fca2a4412b456993de15722b3ccff1a0d159613983528ac7050c100456192b215622afcd270ef234a219fce3d067e38fa2aec143083d15663ec83f88aab0a9c15081848aa7061c00081848a7b362c3f28d8c88a7114c29e4545892612ec24b8e5f093209ec2a2454f964e215a2a6c7e30259152e71a8e4a80f701ec0cf45499c96397a2a3c05509b105ae0b581948a8b128474f853f0a873abc2a0cec31dad14fe1d7839f03921124126831d04ed14f62288aaa8a771d9c0cb4389871a2c241c445399a0e346a299c85316922152298c5fd03e114762d888530a3a053c596866a8a5b17e40f8452993ce1f8c0a3c851028e2162293c5b10d0a19aa292c49503f5148e2d989f310a1147e48985b30c0e1eac332451d829e051c33343cf953e292c1e740bf817a02fc0c2451b8a6e14ec1ee45178d821d7a289ca03001114364fb850b93ca277a0c6c18d15ca064a261c28b0ee6130a283cb3907e114160f281e10989140e11483f08a0304dc0a6813489ff04dc27ec16d026913a630186830cd1139649f8941030d13863b08b370eb9137e4d289a7032d13760e184db8072104226cc033017e05bc01744d7827e064226acaa10a32078411c44d3894a050c268c18915da062a267c193099b06fc0e18194899708a419a44c98072070c0c744c7922a2a7a262c2ad055e0612261c2c30eda0a2a25ec7f707f112ee7268e311c263872259cea71d7509d674c8e6d04e9116e7218e56888b386471944419c3238b221fcdf51c1110f60038dde887737246ef43b19b92379213cc279076110e66968d40886734b46a343a5874a345a218cd031a2d10be6818d1c866f0cdc67942438486333a215ccb5199d0ede65a8cc8876b091c2228e44848f091c2208e2e848f091c21f8e1a848f088c21e8e0a844708741db8df6843b001c1da8de0800f08741118247000e364a10ec21d1b95088e215822308763562215c3ad0872350a1d6c3ab086634ba1d5c3a5086234621d2c3a5085e34121d2c337085633d219bc26b074a337a135c24304d6332a121c251048632da15cc09d03ea0ae212cc4cb04b1077e0ef845a83db077c62181ed075a316a128c1df04a20eac6224327864e0cda225c32708950ebe1d7844a895f3b2476e44ab9d8e3b72254cec91db512867638eda893b3a8475a44999d423aca24bce6304f9124e71d8e50892338e4728448f9c76393a245ce391c9d12267088e26890f37ac70044859bda380223fcded1c05) (q (ReplayFast.packedGroup 6 0x38fa377c1e10db10b4e45782d28b2f376c6e78de30b2d177671e8e3f06de177419f43158bf60c52367c2290f4e1b3a375cd27043234a236cc13702691af629985b1047d1ade0a1851e8c4b189433585b5031516264598588805f00c4017469f8db2061a023c047153512ce75b8ebf0965170e224831c8a3f14ac51c841888df181c28f86db0315011e023846f116622d40e8458f8d7a163a1e3c6bd078d0cde35b869f066d016e70286b70d3e016a2cac6bd0b290a0670286bd0501166635e8e050b3114fe35e853e887f381421f40078d6e1a7c2e18006875b1a7c35b83ac8913381424443239c0a0c8a121c69f048510f634f86b708790e9634f86b707490eae34f86b70755091e70286b70d3e170c12345c78d3e1adc2e3426b8d3e09aa077c69f01dd0cbe35b832e88db1adc236400b8d6e002c67d8d1083931af40e4431d8d7a0c72374ce051c191b9e35b8cf88dc31adc67b44799c0a383a237c047028611bc397804688df11e4237894d0dc21b8e295851904951b8620c8a390bbd1b7611081c103211b6e48985b50cc9108e0a1851908451b66198847d8d8a264a023c47908de11f423d80b71542050c28c86d103ce1354211893b0a6e29bc58c899d04e609041df83d9070d00be023802e8daf19940e683868dab0f0c1c3453b8eca14ea09cc13902691b4e01a80508da3050c28c84188b270f641c34223877e0e1a10ec6b71c0a1a7c10e843f0d7e088a225c6bd0896164a367c13d0c1a01dc10346cd9a6633fc218465f8cbe2142365c211155510ce21982328d8f25341ed40838156020c0ca46c380ce00fc30543c9879204ba03ac07f00ea064a35fc6211bb51af678f8a6f1e4111ae35b8cf908d51aee0fa83f087bf2a844a683de8cdb19a4592866c829f07640a78b5710ad086610c821503291ae6379817315311ade6768cef0d6b1cc454d45a58b4a1272359cdef114237c234acaa10d2a10120a2ce4702891abe1d186a48d5b17b476146ab887209e2354c44104e91a9e28c82068d4b0f0c351c0b9071d1a862db8a9e84a3094434fcc15039a305a34ec4c11bcd157624a855c8d3702e41c64699904a209c0c3469596260dca31ec3ed093916963988a9a84a3094407785a5187d15d641988350cc914f61cb863c876b0da44828574864308cc6988d44828b189c755405b8b860c840a2853d00b60ed472e42338b8608ca13cc5c304f108de2e1823688eb170c23a420f8b86083a10ec5c3043910f62e1843c8447170c11145758aea0652349c25d04811a3e4a689fd13bd0f1e75b826f1d860f1c2578eab0a7e3a8c1a08ed680a3030c028802e80bb0d4c02e834a836337a40d8407983ca026c03c468d8282115c20f458f9c3a38dc249849709420ebc0e4858f063a11241cf8ed71d8617b431885f79c9612ec1de8e288acf34d42fb83c10acd057602b80ea828f057446788cd028d145628a81ca89673b4c76a83411d4612ca340cecb1d9a26d432e467f9bde37c4073857685a728e4169467b8452199233bc005032d0d666f783591be119d625c805705d919ce38f85888ce31a3434983248cdf295c3b4875a8b87354c1148d508177170c05d8661199902ee05d8ce48cc3335c66c8cc515e6330a32ececb07d23b3232dc26106a6029c17a4659807a08940c94025804a064a32ac09d04e623bc1e5834a8ca7015c1e182ec8ca307140e08aaa8c9f17ec0f8464d93be2cea325ccb10856338467181c719860eda004ca69001119265378537132519167238e49077a38a4220463d87422aaa31dc6030d0619aa31ccd27042a34a224ecaa10a3208e2238c4711a26347a0acc66702b2199224cc26707760d2a13ec27d0939094e13e8498846708cc12941f783ee33922e1c0bb19cd12762e1849c84df170c758425584aa14f41378dd68b8b09546e944c184aa3742190c3210b8909ee730827a816f27fc2608a9880a702dc02945b9903a16e22ecc3bb05260e3a2b0c8250ac114060b685008b0b01442c243e988d217621c9c3e904da0e4a283c507153510ae22c842a8c6f1f8c4f388508c6b16c442b4633828607fa2a4c5491d5d18c672f827a8c5f254c4a6823887d724341f5462d94920f82315c3f307ea0612291c7e30a4504060808ac50205125e24b84988b0b02dc0b78584861f0c2c1878aaa866f09ac19b832f038e330a314ce470c4f171472d83208c4b19a4591866a8c471cb4395818680cb315408b8c5280bf017c03245498b8638d42a4827a861f37bc1878df0861737c46f7830a8c4337bc5868df088b70c2c1878aaa84eb116c13a461f8796015c0814619955612b40e2828e8c2b20c46f8420390723712032c0650405184e54d87af0f3e0fc2308c81f13de277a306c19315860642296c71d0c3614b2305c0a7032901861008061040d182668983c10c0b346c6984543873e170c2a146019dae0e7a0d8c1b10b3d0a6e30d8735053517fe6938d2907721dec55645f79a6e344c68d45f585e62bfc178432d83da157c0cb41db9d963b341c0832c83af075c0ed8aaa8be7026c0cf45d988ce06544d985d88be3392c2f7ced71cbe3b0c13d85ed8b863aba2f5c271084d17a63d289f107c1037607180dd0401179e07d8ad501f90d361a78aff069915963fd85648bcb1ed43ab45e38f46181c33245e18e4a28f451545df8e5e298c51545dd8006) (ReplayFast.packedGroup 6 0x8843064097865e3422024ca9b00922a844a683da8093012454d86f50ce6170437b81d10c46193c04e83bf01ca01243398a9b0dee188c0e88315077e02dc40f86f50b82193c04e871b0d8e14640a1855101d213b429784eb0832106c0598ac705d60ba412083510156046427f81ad029203f403380b1012e065208cc6f70c460744327809d062a17ec35c891301d21c741ec8731020103961a582ea812f046455540498d8e2b1c1dd80b71ca62a6c0a180e90dea1bdc211809712a6253c18f83310c4617040f081e50bf60c543278555013a196c3928049069d025e05b8e5315361b1c0748ac708461bdc35c86ed198a025c6e280e5104a188c6ed8d3d1856094432586e10d8e071c65880b715361bb466283b7065e34243668d450466394c0748ac70846025c6e28dcd1bc61bd435c85c9017611ac3738d0d08e2083c6898d1f0ace352411b82550b8a379c23f859f08f2122425683bb0a32050c48985510552209434c865b0b8217ec18a864f187e027430786550f060d3c24c86e9009205ac75b8edf05ae3a8c18b84f908063c341c14317880e106c53183a9062e26741ba83e882d7147c36e82b506c60fd4266871f032103966ed8d3d1856094432586e1038e32c41db832f1a121b346a282331b9a378c2e480bb08d61b9c6868471041e344c68f85671a9208dc12a85c51bce11fc2cf8479091212b41dd8519028615440748e531d6e38a405b8edf08be277c3c78ea313de13e436e84171e1a1c8c6f78df90dd2388c3a58e351d9a124c25d89b508d2125c31885dd0bda165475586271c8e38c470e8e1280931bd42e086b9095a2b1c1dd89130aa203a40f0872907b21c740248101033a06b4398806701ca03640b543839d961d2a16bc3a308120ad204bc6f70dea1ae42568ac70776050c2a880e9094a0a4c36e8765012e20943118913104a1a6441c85c10bf6193c332809d04520d3c30683630999025e35c8143094a1b7426e8293095a2b1c1dd85190aa203a405b845f13be1e3c20b884909ee1c8c1fc82d708220e0c0df857f012d108e37b86f50d7232c42e480bb08d61b9c61582510c961b8468684711a7a083c6898d1f0ace352411b8255038e1bb466283b7065e34243668d45046617146ed8de708fe167c23c8489077614640a189130aa23adc76f84ef09da14bc2758a6f1e1a10e428c81430e26129414986dd0846106417e89a90f0e0bd221ccdc51b9a378c224893b129e27044e783311d46106c31185c10bf60c543278c3f0c1e19ec3a586e91bf2039c48981c71962165c6fc827906160c3c21c8651044216d40c6444982861e3c15487251bb637346f186f70dea1ae465885c9017611ac3738c2b04a2192c3708d0d08e2083c68f85671a9208dc12a85c51bce11fc2cf847909120eec0a18913038e3adc7148edf104a1a6431185c10bf60c543278c3f013a183c3c186e91c4638d424984bb0c6209f43c587910bf6068c48981c718563adc7148cb1068212841d781c904be08f418e8449073e3b5c761826f0c4e191421f843b04f21e4c2d885b509be01444cd81850d9213fa3c9c665087219ac3d1811d19fe314c2e347919d46106c3a58ecd064a26d42d883e90cca08a43d180608cf73b3419289b50a3a16c41f4867b00c11e3e22f89df13de10623c5c615061e19ac116811f01f91e0e2cb8df90f0609e23c3c27313391e0e073861508711e0613989928a3f13e428f85de8eff0cbc21846c78d8e2a6a1dace3d1c7e0dbc1da46c795321bb2360c6c715410ca636089b506511df613f877987a60c723bbc36b0cfd1dce6e78de2876b24241da47719bf21ba470e476d894a0b540c5476b9bde0c1c6f847698b2e1ba23b2c26105f60bd221cc5fb185609441db832f067619ac3d18cff0b8e10c462984390d2e1d8e375800506591d8668486cc80ff01fc2e6475595361bb23a8c00503691d3e2f68f0d0e791d361198d091a8a1b3668986091a361b323a5ce291c461d023a3ce1d1d5638c431447459a8a08ca04bc7170a32105c2e68261012e06520cfc07d033d17361a9805d0b991d0e133834a8e8338d424984bb092e1cfe31884a10bda1cf676187379dae0e7c225473382422aaa398c1f5033a08b42818aab032604842da866a8e470b7c1a987210e451cae0f08728812f01f404b819e8e53079427b87278e4a061218fc953129a0c7a392c26704811c8e0578aaa8e4314bc06c83528e3f1bdc311871d03ea140a237c7a308dd1c7637b862303a2068c3278315030a027406180fa87f300d4164871705ea068c13983f903a11c6e49d845e86e714bc28783728a2b089c28a47178a32050c252862b08311c56297805c8e27254c49d8711894a1b42387c0c1013603ea2a0c4a10bda150429f470d81060d4214cc3f50c560a6436946bd88ce11a40ca428b85161af2385c93b13fa117a384caa10c561272322ce1f1c6219147094707813204021d1c93b074519ce4a785b88bfb08b407f43cf8d8226d44ca43a9947a19ca1d1ca390bbd051e1d189e714960f3c1d485fd0d32051a21ec43d043a10fc382c3031b891c0e21d843e8e031f642eb46a99c261aa21afc00506bd04d609d8134857b1fbc15e46ff8e5a186a37ec1330cd115fe01a857f0342063a30dc61b0c9d12f63ee84bc8df3057c0cb46f392261f8c42846f186de06541b4ce3d06d2)))) (q (q (ReplayFast.packedGroup 6 0x15440e5414f894e0d52099c1cd0d7502d6099814e80f302d403c456191661582322c645153d020e03480828d8f1af420e467b866219ea2fec5cf0bfa2aaa362c5550e4d179636285e484030794040820084b72a6c021825b0c82190c198867b0de919c671a86708bcb18742f246a38a3208e212dca9b00861bdc12d86ff0661096e37b86f50dfe19ea120c25b0481193e6f78df101ce193c76b429f853e1a8a357c16b1dad067e0608095812a067a2e3c16f02da061213cc5c704f11a9e14986ae8d4705bc369446385260f0c351446188c611840ca46a387ea0fcc1ec838682d705ac7654671892e392c39f44339a6210ca1d6cecd13620d0e76683250ce226b41a14233875a08ca21ec43d087e18e43bb469b8a3218ac11c45638a32158a33dc6990e02061a316c91313d618b2339c62b0da1193e455839c885f0cbc217462d8f5a18b2325c5ed1d563b0c75f8ed71da618be1cf831c8a67064455f818e83df07bc370403d807a14ca307cdfb0dd10dc64f386f50dee1a641b845998c7e1ed41ba4597953233140e3821c808301041a9426584ca109a1e9cc55023a314a18ec32704fe07241e9825f063a08f22cac3cb00f910862108ae5083515ee3d883f0845715542bd41cb894614441d3822b0395163e1fa862b0aaa136206cc0d9069915fe629811f823e1cca2acc6f503a21a642ac438385520e0a29ec1ab0cfd0e767658ecd064a11a4233839c8a6306d421e451f8d92266a28ac3bf0d451426318862704fa09bc250873c89e33b0c2ca84af1d563a8c1a0873689c70efc34d44db84de3b0a11dc1cd077e08ea0a2c58f1c3a12ec7658ecd1c6218c423489b50bda17740a28594883b1074589841688df1bf4332446b8a5e0ad2224c9b507d102f66588a99198a071c05e44399bc601fa214c4fb09ce0802021c0430eaa2a6425c4423899a06321b8c37113bd0fe61df807c876738f471f836586ca0db455543a3954214dc0f3405384a2014c61542dd92b20b7418a81f284470f64111438d9a9208da024c04909b61bc21c1c3bb070d0dd638c87a307e10d562a883a10a290b9e0a186a685cb0efc1c7404180ba010430541c199c21b8206dc3b306a502ce1f386d080ff37e4374404380862a844a683db1535010e03f804301660ba41df8318816701fc1df82e900862a6c03f82d7016e050c28c86ed153219cc0e88225034607044a986d10166106c35c80db017203841c740db8aa203a43968519028608940c680b9071e01d41cc86470c2e1944298835501b607fa0e0c81f0d721e3c30881e30c55051e307842880eb063403a81a1033a03fc2e78461050d02f61db832e80ff1ae402180b7028e02f405b8043044a2a6c0a382a90e36050c153851905ce0b8c37b82a100fe15441c280b7055214643768a99095a03a4276852f09d61e3c53783310346155409a86c9035a0dd203fc07f13de277c105831e817b0aa428c82a70542070428c81430f1e0b9405e862a86c70aa42bd41c192a6253431784d503810b960a185190f1e01e4315420b83c207060f2818480ff00ac03f8190828f010c2bd80b71536051c0a1804305ca2b1c26c872b0776089437b81c1016e14640a184eb071a0cc43c741c1863e196c4ef89ef06ba00ac1d1414782860eec0218a9b05ca2b1c26c882503a2068c2a88225028e12b456380e9044a066c0df81c103860e0c32d8195010e01741b18267069e061402c81e109fe138c10541478326010c54d8ac709b220940e8838d03461bd43958043006e0eec563865b09b208941d1814709c61c941fc8184828f108c0d586a5028e035c10244238c560ad420d83a907890fe60a484fe8747065404383a30a32082a1d1c05900d20d321c6c1a30aa212b4074852f07061b240d68a6f03be02e418b438389da13ac39284ff03090dd60ef83178b9e0572172ca990dd9075e0f08728820f133438a8650815b04f40c9403b807a00ec428407f8832105c275807e809338f471f86f106da0d940eb40439536041c0248043015a254c4a681e6820f2a844a683da81db3a8c2cf84791c4238a471a8493092e3adc2cb85990dd238f471f836f0e96242434040ad8086012428c8143016e02b428481e103ca1e3c2aa837b0e4a0f62056c3bb07e60fd41ec838705c6155403ec09b0695010e54d8049008601f44a9894d09aa0ba44a983bb0e4a0f641c3407d903e0c5c05b89df13de1b441f983f5077e0f641c382e880872a6c3638049062e146405b82e505520a9c171804313de277c4a9894d0c5e13541cb4043895a2b1c1dd852f01da14640a186d1082e13c431580c101360e342f9835100fa02ac05684cd06ea17cc03e809b06a202ac26681eb122618fc02181a7020e1a2c336866b045216d40c440438dba0e0c02143758e1e069c116838303210b961dd8049070e0b944a9894d0e4a13541ec42e580920eec1c381cd0d8e2b1c54d83170a32050c05b80c1018618ac20c872513de0f644ef81a503c2135427f8825104e0dd434c82e50d9206b40a4864f0c92027413980fd05ea1b0c1a8428b92260a2a1cbc1e50aa90e0e1138aaa808700ac237820100c2081c021870c86eb20944138623062a074218bc0b70e360e8c15483bb070e0304061862b0e4a13541ec42d7903e1c2a0b5c6bd1d9904661df83d9047503961ec85f281630e5c1d0853d0ca2) (ReplayFast.packedGroup 6 0x277c005847104aa341c68d83bb09721c6c0a185191d4608047868eb71dbe12b411280750f2e1ed404383f1023a34c43a28dcd036237a423f847901da041206ccc2b1226094405e876108621d146e681b11bd211fc23c811f0e161ba435581ed0abe0d64145858a8163344c65885c9017601ec67f8d0b1a3e1e2c0e3804305b202dc25c8a9b096a1c6c0a185190dda331466681c10ace002c238816f0dea34f41c682550dee0a1471481731d46154472982011e1a3adc76f84ad01d21b440f184170dba13ac1f983f51856094405e876108621d142e282eb07b20b941748ddb1bce11fc2cf8479047e050c14c80b10136036211fcdc51b9a11ec6f186ab03da157c1b583590cba1d2208fcecd12fa26043ad87570f0a19b4332815f0b620c9208ecd2704361bac36580830b9e02a41f141059226197a076c8c71c7e384c24586d30ce102fe7298c3f07b20a041748dcf036237a423f847901da384a03dcd131962172405d800b078211cc05b8a9b0e32010c16c878b096a12e437a816f04023c3475b8edf095a03a40e3871b1d4614643768cc502e61bdc6668285038238a47298d0d0aa2347c69e84611a6a0e3405e82550ec21d142e2807b13de12944ef8dc512a60cc46e682e10842068c0a9815102aa06c46f4847f08f20c5c0fa87b50f6e1e1461f80750cda1b6c61589130c5a147405f8551077612b4074838505c60574390811e817f01440c281d70dde0c7c3648a6f0a5e19bc3ad81050afe0d0c3b3823f074a1c2c355853a80f70f046898cb10b9202ec3c581c700860b6405b84b9153612d438d81430a321bb46628ccd0382343468f8d350dea05bc37b8d3d071a118405e87610e8a1714005847304aa1544729828502e608047868edf095a2b1c07486d1082e1b7427584f707e60fd408e83f507e60eec11280bf0b1e135c3cb807b08d6173208ecc2b06aa30fc1ec82e91bb6379c23f859f08f211ec08e8280862f0fc439d84e080eb08944a983bb095a02e403a8033030a0784377831f035a14bc18b411d874a3154629811d078d11ee0768e1285d70b8c2ca855485d30eec17482eb05ca1c842ed835288d709842b7430b8d5601fc18586ca88c710fc28440879d9a05ac4be898108ce021c391875a88c303bc1aa8c3e87d3143c23543c780ca11842bf42818d560a0429f4383933a2cdc4cc42d982de2a845ae83df153505be23d80439536010c3ca88b1115a0742023ca6d0bc9010e54d879d008e010c0b787ab0706030406182d88503086c2bf416f8f3a011c021816f13de02dc54d820113be254c170849d09aa07942aa822282df02dc3ce8047050205bc38d83830186030416cc69b0c56078436242818f2a1eac54d427782461ac413b41a793ce207c4ef416f8f1605bc3ca80470f3a2a6c2318dc50da2050c20e81a7115a22c40e841a7985609441fa83f31a7a394c0a18ac704023c3476f8e290d0a069c67f8223038e32c421581c11a26172405d8d0d1a3e159c1c684c1001611c423b84b905d20b646ed8def1bce12146fe8479050202f437642819bfa3adc7518d130ec210c43a28dcd1bc60f1c14086ab1d9a07b42af836b07d1069e30d83bb158e073435d863f0aaa079438785f3034e06740fc81908d0b0eec0fa87b50e1e1e0a231c79d08c61c42333c5b10d0a199a1b1c6430e3905be02380b702de0d8c38d479b8c7e186a0b7c79d0f161b4403c862b02de1e6a100c8b5116607420f1c2250da214640a182010c5605bc0f147ab916a22cc0e847a58c3a1d723d0c65108211e7654d8aa10f2a2d741ef479b828608940c580e109c51e660ce80fe87bf2a843978a6307bd1e5e00d8019003a15ba327cdfd08f114fe35583c10dcd0f1e75b86e908761b5471a84930976125c31883c70bda189c7618645095e10fc327853e8f2b011c12d479395420f9c29b82b48f231b9c1d287908a1338d43228493097614223c8c3c10d551e3e3f186d085c30a8439242df9bde0d6416f81ab05c11e2e54c8a9b0dd91e1e2e0861a8f07155411147798cfe06a41ac4777922616bc18042e19bde19fc170805c8517207c14544399bb60c0c21c474b812a06122c6c2250b191d2603f870a8e830cb4355423d865a000c37541c9839208f239fc09902051cde39b84fe8aff15fc62a473d9c8e09ea39bc13703360642399c64504f51cc60f681b48e5b1e7c334472b8b8a379a394ce4904f514f629e83588e4f00ec0c54723843207fa29dcddb1b9e1ba46f18dc5060601fa0ecc5b103b219aa13bc7190a761d22126c24d04ed0d5e2fd83568e3f29643ae46098c121d1238ec9130b5e178a38ac0ef076d1c4e6fe86d288f711ec12d427f9d5a3afc76c839f064e072411e877904fe0c14769470d9b8a1ba2385c6d50e811bfe3fb85608dfb38dc72543e387320f8a2c5c58b00fd1ba61d8807f0c1e0e6c6ed843a863b3b4c18e46e799fe344c13c451394d6144a370c6410dfd1b2e6938d2904361b2a244c3bb070d11d607b81d084ab11d412a420f841e095223bc47508ed097e10784768393072412f424d8392093223cc47909111b5623c8e228da711e471041f783ee1b9a05dc0bb0dcd08de6a582368d9b338c370434386863b2a35dc1cd0da90dd61ba8a9a86e70dcc550461b86ea2a6a2ccc8b10c3512f645684bc894f0f940b884950b050d562cc8a9a8397)) (q (ReplayFast.packedGroup 6 0x13c147431f896a194a18dcb2510a900962668195004a0a3a18bc8b9116e2a6c0e843118f362a6a0a9c3c302a5062611281430b1a2bb40c441b395da06ca186c1cd071d019e25c805700ce19d2185c3cb01f90bee139886b05d90bae3c887310d550ac60ca824f056100be017819485d32a642668195029606e2171c4dd03290b7e75b808685b3042439f42a38442081a14cceb71d5a3afc2598ed90c5d07f605b81fd05da019e58282ee80c7018c022834e809b019c026834e8517341c6908566850b07341c3428193de27b40c8427b84e20eec33a809b0aa909e61dd826384e2017209ac5210269095676b824b873e112a11fc55b06f108ce550851907ce08e210dc09b0201068644586348317042438340d383421e62067c0cf01a6062a0cdc0810335085e489833a84271dbc2614205813a19f407d4203845218ca100c2290286062a0fdc72f07b907b602b85d1079603fa0f1c81f13de125434741d984a2116466681c1076e0cbc3b08cff1a2608ca0ebc6b50a0d06f604f82ee83630eec02785cc835f050422b841a820b2294082419b8286174a0bfc3110aed05ee142867a811b0bc404682ec82c70bec0b141778646122a0b7c26305f60be20b4cd271a52086c375821106120c320b1c26105ed039e03f853b0ed6039c37586aa82bf244c29140df81be035c0ff4155809e0bc20a9c3d9071d04d609a81fe81a303441024151832a0a0c02782f8826b085c1098194826311740de411d83c21402082c8a9155903b629a8aaa81d314d41e440dd83c2079415140d9893607ea066c28d0bad02fe0bb81e1029a04d2058c08b01420bba043ce290c8a12ec313827b0c9501ee1e1859280eb015c1e18653111a0be2029c9550b7101461e88b69049500c654d816f00622a845ae83de808734c411b40319a2632c42e480bb00f633fc6858d1f0f16071c05b8a9b00861bb46628ccd0382159c00584711a7a0e3412a816f0dea1bdc14285b71e1a01d40b381d102a2054c3118131138a05cc25c84ad158e0aa407485190286207c6ed80871b8a13046f3847f0062050c28c825100a630ac0eb80dd0d4900c605e84310ec21d142cf80bf08f20d043f180b109b2244c0ec89131bb638a425c8eb70ab63b7c69e8e5300a216d401886db0cd608a43c284e102be03b469382070d5613b421d8e1305be14ec3698462816314640d189c5139e05cc1dd85510552075c315840705c229bc29781850dde1b240ef87570eb6266c0bd87af0f6e1e144d0816312d2268c1ca83e101620c6c05c81af0bf902fe0218d3d1a2632c42e480bb00f633fc6858d1f0f16071c05b8a9b0ab61bb46628ccd0382159c1c680871b8a1304005847104aa01d40b783bb02e61bd437b828502ce07440d1881f1bb6379c23f84791d4638a42db8f0d02a6188c09884b91d6e12b45638edf0aa2394c15480e91b9a378c05f80cd0c56100c0298ecb017a1c2c21880d8819b34f46898cb119fe071c2ad86ed198a371428c86f50dee0a142db8f0d02ce07440a881530346188c09881731dbe154415482e10842041402984d9017a10c44898c2b1bb637346f18d130b9202ec6858d1f199a07042b3838d0982002c23882551bce11fc23c8ea31c523adc72980510b6a00c436d866b078e1e14270815f023a149c1ce870b0dd2033403f411d987e09e423d4105828614644e781730552075c0c284070dde29bc36481490eae1d6c4cd817b0f5e1edc3c2816308ce26b40bf839501620894030856e817f01ec0a185191a2632c42e480bb19fe342c68f878b038e331466681c10ace002c238838d04aa12e42568ac7008601d415480e91536078c36e86d10ce6105c61584eb09ee0fcc1fa80530cb602f421880bf0f6a140c270802b015903b63ba86770431036618586e8819b1aac0f68358816319b42ba80b50df102b610c82e6810f1e2c021807500f605bc1dd81731536059c0e8881f0286146456382a9094a1d942d484dd107220dc19d822903160d7401a819503ae018203dc3c11a2632c42e480bb0f16071c021807b08c210ac0e08d0d1a3e34d400584731a7a0e3412a855b1dbe05bc03a8e53016e2a6c154816701d21eac40f8f0d1bb612e456384ad1d6e07440d188b102a605440aa8e290dda02f43b087450b8a379c23f859f08f202b4058855107761c640b98317044a07d43da85e701720264352815d0b9e0334297865b010e0a1a058c9130c5a1e8c1ba85e307ae1b6c3db8173139e080c30a85b100a237346f1807f03ae02c41a384130c560b84203818514de147c37740b19d4618ac28c870b075a1082056c16f153601d40b3804300f61e2c0e8815502a2068c15480ad008601ec03a881f02de2a6c0b3878b03a222c41dd815502a612b456385510e320aa40748173062e08940fa87b506ba02e40ae82870b9e14bc32d40ad8f461b6c0b9805103ae10440cd862b026a1b12043c4cd015901ee54d816f15422d741ef407585b2010c05b8a9b02de1e2c25a84b90dea01ec69e85511ca632c42e480bb001633fc68584711a26347c1008f0d1d6e3b7c07481c70e363a8c28c86ed198a05cc37b8ccd050a07047148567071a095405889ef094a277c6e2895302d20cc426082e10842188c0d1815302a2055406c8d3d1a2632c42e480bb19fe342c68f81c7198a33340e08567071a371426080b7096a) (q (ReplayFast.packedGroup 6 0x20942854217917214b2104c4710411083e1c6820e84130b44107419b81de11620c7c3f708c5056e4ac81d0825f344c1e08576822b1ed4188411383ee33fc0058d0b08e103ee05282ec81f308a4268404d8132013407e40d3953622cc45a81d081a327f438d40cf8d120faa066c3ab0a7d02f641585d6815f07842ea4087850e0324068400d802a0034105819a803b007432081d0805308bc29a8557025d0076397801d07fa2a7a00eca9f003a127c2518a63010e00a44e4878d09b2253439781cd0ac20f7c05b8057079609cc4c782ef08c21d5c057809d0cf2195407d822d01d900767298087005212f44e484d913fe33140fb800b0dca07bc68684710d7234f43c687891dbe298c0e6863f019a30fc6e280ef1a26097c05e8d1f0ec2159c3a2838d0a9e082423c801d153d021e54c86ec8053044c08a86990226136425e894d1dbe298c0e686ed0c9a277c66287890f1a07bc4f781f71a7a1ae4686800b08e200a425e894d0c9a1ae44ef89ef019900a66e2837104be18fc7298c3f01de344c05e8d1f0ec2159c11b87450a9e082423c8a9f003b376c6e68de31a2630fc75181c719620f2c4a6872f1166178415e856107be050c48985df19fe38a4295843101ce1b5471a84930976125c31885ed019e30ac175843b00523a8c71484bb0c6217b400e802101561dac0b58565087e12a429b82de805300a41db809909ea017c08040299856344c61f81c7196213340c785b5010e000c0148101013a1d7415f80f8810f3a8c0b58195095206ac0da843d01a6021a07cc15b032d034e75b83e70679033e02b83cb019e062c1eb853300f2034c26680b10ce5033626c805701f20f2c4a6872f039a18fc11d84f909de139c14985d90eca2a7c1fe88b30bbe050c35b82170b7e063c06683b70999136654f805309b1167e02f83770201136637a85c0897b156c0e684d8858b16fc36340cd822a0b140664167927e12f40b385b8816b16c405a86628b272a6c31f85a2887310e4310807e876f0264026810086f701fc30786bf08750a1627d82a90b260f0c1bd80c3050a0edc15484fb07860a1435a85930b322a7a1dbc1a309ea1ad40f083b7013a05e454f45938552164c27d81e100f5164e54d800103a1162655085190f25092600a82488b030794105824984921c5a18ac7350629068648981a089870a742ad848c81cb005400980e4810307ac04086688413376c26141b3836608222a7cddb04ba121c38284c08987171426144838802120c11144cf849e0652261cde70b3d09562f68254897f02dc147421f8776087a242ca650f4911fe54d87a703de1bb21f7ca9f06fa0fbc2df86b684d30f0c134446186a2109c04e8a6f0ead0f5654c8cc307aa162a168c28b0719085e16882cb083101ce09e8073040d057e2d987a702be085c34c40e9897e03a21feca390b1104761fe811c84bb11fc24286bf1bcd07a640f87fd0a16153a071c3d102f503861e180b90b0901ae26181ef0b0202f41288c2b1536164c54c806b01720f0c1eb820b1a7a005400082a10d4a1d142c280e301c22a7c276846103a20f440b98cff04ba341c0f484ce89871bb454d43b78e86061212ec25d0d26028c213427784a20eda075c7a30c0e292c13b40d581aa03aa199c6b507e10606444888703020ccc2614593801e005c10545858aaa0e1a267cd130c0901ae2678593153207bc2c080bd001a01ac1288c2b0b0a15522c9ca9b0dd9133e0f2862a83d3349c1b581e9099d163604580a306a5162e66681c08b0734f41c645819a7a1d3226fc0210046137a2bcca9b0f6a0fc22bbcd1f1a6915d61e9876280d30164034834e8a8f0a942a341638776058a26fc3bb065d06ee0a481ba83fb0f2c0fe447b89be0e0a03bca6f0d92077a039c07300ee0642134c2690ce9055614184b902aa11ea2a7ca6d07a21a7a2a3c2a90e350e966ed867f090d0b6e2d982da865f0a4c1d242b392260aca028c52b0a320142122ca9903860cba0eec3bb03b9090612282408a2f1dd428b435f86be065229dc2450d25149603082ec81b31bb406c8a988a4702dc4fe85f48a432a6c37242559d8612a412a413b8276005c105851900c1147e31581850a3b092439242898a6e0a22287c3e708a6107a285c94f07bd1426550855707f514060f586a103e10fae47e83ea89b30a9424444b3879609c433a447b8b42065223ac0f901ee07421f0c913148a27c43d483e0882f16fc3c740ab814602ac20b447395420fdc2ad83a288d717e4336431b86362162186c3bf061903b629780ec827f04fc0df853288c705c42c141af8d1a2bec0d741618d462a820abc16102ae1d6211ac519046a2a820fbc1f719ae02ec2e48cb115e23362171c7a305c5112e3768a9a8827153c2c043e98f0e2a6a14cc69b154109de0958276819b044c066421381f211d20c0c1810425080e3d1820284031e9c10041fd93fa07f214ac3e9154102fe1fe80be81b30a5406c427f84fe0a621f1c6ed15350f7e456870085f70aa417d420583ea08121ebc2a70a8d014e459805287a322c437043c9803a00640ea43c78046007c0ea43ad8d0e1cb21a1c9f50a150bde33482290c490bb620f83430321009e17b802705d907ee0fd8aa0874b0a0c1c2c2f5158e0bda028c05115410d762ad835587da1492171c7a70d9e0b8a1a1c02b0af10c7e152831e865f) (ReplayFast.packedGroup 6 0x14a4075833f091630ac6898de30a5a10c471a84bb0c6209f42d981730dea3c3476f802f1d6e12043138e471c62387470940199856244c2d98aa11bb632c42e48c3f01de0f04097838d038e331438a80970c121cac30387a3041e153c1e58d131e1a3b7c7148ea300fa006403282630f223adc12a839d08de02d432087d903a101f62d98aa1198a028c75b84b303f20a9c03e40a39d4632c42e48c3f01de083c1e0812f071a153c6ed81c70e2a025c304872b1b8a373421585b31e1a3b7c05141218e0612f203ec3cb097214dc23c8587002a00a403e83610b1100f654f8cb10b9230fc07783c1025e34f41c6820f038e1d546628715012e182412e85b315421e8c4fe86210796344c7868edf1c52181c0908dc5103e1c6c6e686f51d460fac327803d1856394c09f8173028a00641b7806504c60e7424587911d6e125c1d8870d094238d425d828c828b16cc090803d1ca630ac3108cb10b9230fc07783c1025e34f41c6820f038e1d546628715012e182412e8dc51b9a0fac327881f13fa1c6c75186f51e1a3b7c0178eb7014504fe489859508dd028e6e28dcd187e344c7148e13068e38d409f84910e1a125c3c88c55028a314a017c3cb00ae2a8425c82710a6e17ac2c881f901460a9c17c80a7018600ba0fccaa10aa214441fd403d8c4232c42e48c3f01de0f040978d3d071a083c0e38755198a1c5404b860904ba04846e28dcd07d6193c1e5805701720b640b98e53103e27f438d85b31542072c1eb8ea30dea1d547868edf01463adc6e2881f1c52384c1a38e350922125c1128797007a0caa051c3cb00ae12e429b85eb0052028c1b081f5036e0fa4000807c82431d5469e82d702e632c42e48c3f01de0f04097838d041e071c6628715012e182412e85b31542384c1918e530f461a9c14f82930c0e344c7868edf0496315462981210b0200440a185c100260a1c0a981f90ed9092e4898e131d4630ac14f8293198a0f2c61f81c7196238a43c88dcf06ae38d4248849705aa00641b782631c963adc31885ed1d8612bc1258581033e3b5c38b839d059a0c3423742d585260b5414983cb00ae12e4138816f0b710b5675b8913094a38a470983571c6a124424b84dd02d612841258ed71d8617b43188e4b06d20ed4266846f08220b5418645c19542053c2c084a50c561c5c3848295059e155c3d045b98b220542223c519044a050c2b480fb0da105161e9869702d6111a09fce291c6a124424b8e13028a2a7a01ec79706de0da437883b5099a04fc445818d13de00f22c4c5c703710e4e550839304161622223c3b5088d137e13084de85cb02e417245b387522a7a15fc371057e11aa2a0c5550a760612095cd290eea349a010c023004219fa094c12902560d6200dc019003619fa1d8cdc50e1a0ec4218450b8a16189a258c0650a79126e3188f0d0a810fde25883f7093516862cb84408b3b0234266449b82e2126a2cac1a10fb217022bdc2930bb20b1c16680310be90dee1bd8e1c890733342414355854a156c1aa45678a7a1c0a296c07f0ed21acc29645499b9a3b0c1ab854889271cac21d43479b9a0d5a0b0c58102c102f645680bc85df025c21742bf9342268c1a38545057d058e4f3871b016e0914036819504c2058c177432b82d6111a12acddb1b9e1da42158de3086238d424985f704a9028e051832b0a6e0d841a9453f80ca19fa296c1b50f210ea606983a887f714dc1f383fa822f026408b80fc86af0fac1ab41bb837e06ea226c4cd0821111e250852c851b17bc12541b3851a0f6a06acd3d0641031606280d480cf09c41e580668147111c22681b28117022c0518350887b10f45504367927a0d9a299c0d3145510ee389859d087514b62f8824a84ab125c31882548a5733fc18344bd8c8a12f228fc3bd1c5238c2235c7a308d5086e0e1804f00e101ee1dd807b07b2086c2aa439795420e1c26a839702c1129e26284a68a3b373c1d844c383021d720e9c4950da104c60e9813082df12e402b83c302dd126e24d84c28a1738a432242638a6e098a280caa1116e169a215c64f05e610aa27cc63f0f3e15ea1eaccc307a90d5e389843b05e71afc6f1426985e62c241774017953e22d41ab4015802e00542aa826889e3125410044e790de219c42c425184a20704366866104ed0ac619e82b0836706cc54c44d9894a1042260c6ed0dca16a454c41d58d5607543bf44bd8c4e1202183c42f08b20f320b1c163060e2162241c1c70381120613784f082c70a4c0b143679472034c2ef4265899a09941b0c4cd06c20d9c32844798a6e09c42ca446d871a153a230c2770efd01f60a6844d00fa061222ccd130efd10fe1cc85fc8837107c57d841a887b082c15e40ef81de070436686610e290f560cd8ccd0d9a0f546588714841311b4104420f80160f04238812f041d090e0cd8242887737fc36944319bfe1b52215cdff08f10ff66fe86d484bb171412e43eb8b8a37a21efc4c104b908de6998236879b34cc3a241f783ee342a05dc0bb1a150f0605d8d0c801702ec0054337866e10c2128c25108550eae128845881df03bc2154025804a2a6218ac3d90e950c4607b850085bf12042414297852e147a05ec94f017900a61e6802885230a4428e42d1929a177a15fca470bd10af631e8aa0850f03042f94249916a0c52008c011049104ee007813a8477))))) (q (q (q (ReplayFast.packedGroup 6 0x30c060862b0a322a6c39781cd0c261484097894d0286298c101805700be080c1aa8edf1ca6376c6e28d3d038e33fc097852103de341c6628c2b196209dc1838dcd1bc60eac05d828b071a1cac005825f04ba10c461f8eb71d46128c24f84251c52028424b8025045e08b4689803d07660874051850b0c62136c1d786a8804b2a6c097872f039a14841018e53084a2a7c531894d07960094714849f0946080c1aa8edf1bb6371469e81c719fe073429081ef1a0e33146158cb104ee0c1c6e68de3075602ec145838d0e56025c005825f04ba10c402b8c3f1d6e3a8c1148221030604cc15583c500fa1b2415483b305b2152c3188d13007a087470f8e3104de05ac18481da804b127c25189ef0186030431583550a32050c02b807d004a244c0698519079625340a1820300ae02dc12d89df0dea16fc14286990ac6081c0d985fb012202741be80930616022c12c808504ae0d941338350804b01b401280b104c202a4210405f8ce6107c05284cd05da0334208850302660aac2da87b7051e1b2405b899b089226b44d8854502b101661bb805f01f9011602c804503fd02a60548268884b2a6c54f83d1047607421e2c9ef030612fc4ef4141899e05041e2841a85b3148c3c0838483b330fc615843305d60762005c0bb0015080e54c8a9b0dd906a675b8ea30926152c31886ad09562a8428c844d038206a40e481ab05b1018e031820286b3244c301868305ed06ae340832500c208a433340cd84521e9c0c8401b8036109204bcc3f19fe37146e68de30762025c37380cd00fe315462981ab0d220d62221c6e900fe033422186e6843b30fc10e444d9d46124c6e6854b1bc618c412586ad1d5612ac31481c11c62072470e81bb00fe0e7c00d86ae819b37146e68de301990e1e1e183d9070d111e0a18524819b0334386411b8a1e107c08d835a843b049410e40cd80fe14fc066421d99fe30ac381821d025206ac31c8530888706ac09481b4824f14f409381b4887f122406180c10531087667f87030042006c33f86eb043910ee389843b0042006c3758320843b019410e4437886e110c20f442587921c0a204c425153d0f2667f839d064a0f2420441d599fe0dbc1b4842503a90c467518a9f1c26124c70e820f1c62125c1218631051a1ab431484ab049b38f471f836f03822424188824c8863193c21583030b35049667f8c2b04ee1dfc0924425825618e42ee43a988b208da175c0790ae9049617581250751103621c8e1c88131dfc2af86aa87f70d0476b43e9836a0cda1e0c3d30dd50ebe255827e875333fc355857501990e862aa83bb071d00fe01f826883170efc0c540cf9242033a1c8c4df03290c76206840909a10b562478629092e3aac2558ebf1db20b520a5c14b08ae113a137c6ad1dae0e7c2478629092e3aac1378ebf06390c4e76f839e80e30c4c03843759c3e0bea16fc72b1b9a02846f1849700fe128405182de85cb070431484db05c90a36751828c84973a8c12541bd816210940de841c867f1edc28942b1894a0ac215fc4a11c3a070471881c90e7a0afa143c95307ce169a125c24b0ae60e7c0dd828703910cae0e3858a862306ec3408600861b06ec0e442d583820b5217dc20f1c62125c12182fa821b071c08642fb894218c43a7428d9d560a32179c48b0a96125c24d42e59dae0b5616a824c85bf070431882bf04990b6630081ba85ab0e7c0dd42bf8a8606ea146cea3049615cc1cf81bb049a0a1e1938255895609541828eb6848f3aac125405b848e392402d426f84de12a212ac5ed0951092e2f68ec4848738dc726420f9c6a1242005c00b08e107c678585c283833c341d741bb9e1a170a0d9c1eb03e105be56b843e82c30584550416383662a82088c111062100263db800882bb0a4c0b7414587fe0b7a098c49f026104fe27c8a9a825f1bb454d41218dca063435c4117953e006411d83d103a1045624a84c508c5043612181c081d724ec4f189f513bd03a6191848e818b006c3814019953e0ea4550835500321b92051ce29014502d61d085510721006608a8018814712ec04b8e34814338a42488e351c260d1a04bc3fd05e610c203ec55701d101e662a869718a5006600c8a9e807b344c3b4807f0a5a1e4409384b080330064353803d0e32137c30387a30796015c2bd81cd026619b436d811702e6133426c402f82da06ea00cc913007a1d541e58057003202e416c802f00f21f8c31b865702e6186c0fa816280f316cc00c802f15420f2c05c805700f2163c1cb85570396015c1e580b905b21d5455086f502e601f40fa837507d2195c15989ef088d01f61eb80b91542015c062815d0a2a043408782a10c32082c14a402f80ae0aa441282e5018a07d437a83e88033394c38c803d0c0e1d543d18d3d0796015c00c893b0dea00bc1548699104a12cc320846b07d2184c36d81f50f6e05cc4e48117057e0e0c13982fb070a00c420a80a1089900be7298d3d038e32c461f80ef0eaa331438a80970c1230ac01e8d131bb637146e68de3003203ac2968e290b920f04097838d0e5610c471a84bb0c62083c2a7842b122616cc55083cb1e1a3b7c294833f091609f4017801f00ca098c3bc87911d6e0482017ccb10b9230fc0778d3d041e0f04097838d007a153c6ed81c70eaa331438a80970c121cac6e28dcd085638a44898e530032) (ReplayFast.packedGroup 6 0x3adc6ed820318560eac67f800b0176017c0398aa1153634f4689863f04be1ed404b81d708fe32c403581731a0e0a2c0e38dcd1a360e341f587550dee1bd42a78431198a09dc3bf805b153e038c71480911dbe394c1884091896a125404840738406017c54f802507761ad409f894d153618fc489814309961b0453182490af205cc0f081e5050a13d41aa80d3018214cc2ac81d10f521554517827302ca159402e83850826029c08284cd13f60a044ef405f9b8a009475b8ddb04063a8c61583ab19fe002c05d80c31c522a6c31f8143038e01cc55082bd093a146476f86ed198a0cac683828b08ee2a7c4898e130126158c0f582db0a4e32c4054827700be10bc2a7869d0646344c3bf8d3d060e016c6e680a1014638741298e31094207040e481bb073e3b5c356873d0e660ed40ea80c48127384c54f89131b8a30ac1d58cff001602ec1018a9b018601cc15e86ed198a0cac14584771a0e3b7c55085190286009431f8eb71bb63a8c1148227044213a469e81ab071a153c34e83230d2a14d42978d13061e346c3898e53012501ce0128a9b01de2a7c10181730c7e244c36084cb0ac607ac293872f129a298c17380d30a32092437287b50286145c03989ef0dea15640e8869902ea05944ef819706fa263c0ab407380c201cc015835f05ed03be1018a9b153e0d5436040dd83d6158a061ca9b153e08ec1e881d0808f188c02340c1847609240e840939c5237146ed82f31c7a38fc1b78409121214f404940a99226080c76581ab080618ec27485b501f1025e35a857881270c8416f406d904a0aca02dcddb079a15c4073402d92262a7a012c203079600b40128a9f15360a4c02b86e50bb20b1c166803105e100f61d58cff01760a2c2bb83c10219009654d86e51bb637140128aa1040634f461583ab19fe02ec61f8355007a1d54662848305160e3434e800b04be153c76f806d1a26071c7148eb71d4632c4035821d024a10c46e680a10ed2028c70f82530e6638c4356824b09563aac0e081c903760e7c76b8ecb1d9a26d44d98469036a1de402d836b0abe1a0201ece531bb63714101806d005a344c0128aa11a7a2a6c1aa85190796050c2cf86e5196201346e68de318560eac67f800b04be02142a7869d0862028476f81c71c5230fc75b8ea30126125c2a88557015203cc07a86ed03b6331410e8097007a0dd202dc05b1c2501663bf81d8805b2a6c0a183cb004a2a8428c820300ae0304061862b01ba053c25280110526160414b841b02c2171c37282950dde155c26486dd029200b417e805881bb0094550820300da344c1aa8edf153634f40e38e29187e376c7518c2b075633fc0058dc504be1b946588085009a153c34e84311b9a02846f18e53092e1d54662821d007a384c2858e1f088a11040518eab0e52092a054c143154214640558de31d6e3a8c03f80a30c621ab412584ab1d56070428581c90e0606ec1cf8ed7070205ac2bf8003015102ae33f830f041a0a8a054c26b0791027e2528143099205ca049cedf0126331437640939d46344c02680851b8a30ac1d58cff0016097c2a78ddb0d3a10c405084971b9a378c61f821d007a142c05186310519024655083ed057a0374246408599fe30fc0778d071a26346c61583ab01760a2c021823705d60cda026ccff187e03bc6838d1b1856013419083cd000a1bac1e9833680fb2a8406080c304160a62036ca9b153e08ec1e881d080b30bc40d6805880bf33fc21783a8809b03bc6838c2b1a360c841e6812b07d100b61418195013e0e12012ca9b004a190c320801d02c62a7a012c2031536009401686c1153d00b60b983cb094a1cbc0a18057009a07d42e883f10a06033410082bb033a00b2026c6ed0796004428c84a50286015c14f84df0e1e14842c08185099201640178194805b0b241784025953600943608a9e804b009454d872f0286080c02b8519003a0f2c016820302e500b6016807d02f900b654d801d04060f2c28c872f0286015c026805f005a07d41f880cd033a13340de80ab04c201b2016c203004a017c6898e29009a371461583ab19fe002c05d8c3f15360d543768cc509060a2c23b8d071dbe0f2c0e3814300ae3adc6ed8ea301fe34f4290838d196200b41ef869d04ee049410e816b060e373c37484310142028c129873309421ab476b839f064e07243be8ed31d7e3aac729850a80fb07d428180458b960114081406d89e6109a02fca9b153e0f4411d81d0809b371461583ab19fe002c05d8203187e2a6c1aa86ed198a120c14584771a0e3b7c0e38eb71bb63a8c251849f1a7a14841c68cb107be1a7413b8307086237346f1804d045e08b4689803d043a017c54d86f50dee038c54f405f9c52028405183b30e66094c3568e530a161aa41d7404d9bb637141018a9b1a7a071c67f8c3f18560eac1aa86ed198a120c6838521196209dc1838dcd1bc6002c05d828b08ee0e341ef869d08623b7c75b8ea3009a2a6c54f83d104760742026ce290142344c01e821d01461ccc12986ad09562a7c0698e530a163aac75f8573073e0c9c0e4877d1da63b2c0b5840f04b60912012ca9b004a1b0454f402581862a6c1e581430406015c28c8025009a146406181cd0e5e050c0fa80f10a06018410584f50002074454f85990931013602c820b09ea01340008a9f07a20742012c20302e6)) (q (ReplayFast.packedGroup 6 0x15e42818173019a00ac26b82ed088e1b740e285ad013213b41a6407f9a5217fc1968181019d01e63a0870c80db0d640cb406980360154101805f1536002461583ab19fe002c6e289fd005a34f412f80bb0dca32c4128828b071a0f7c68381c702863b7c37b881f1d6e2a7c0f48e290896331413b83071b9a0fac215806912a6277c1a189eb07ea0fcc1118e531226006c54d863f0a320e6c75185551c2607940728713015207ac17983ad069101a654d881f122600240a187b5077e18fc0f385a514de15e428181730f520e5c03e800105c207442df86170986104a004c9fd12560022016c63f0ab60fb42d2857902e213c42da802c80bf015400d8a9b153e0166029824903a100b61f689c703a616fc180802c80ab344c67f8c2b00b2006c4fe881f0406015454d806912a6277c4f68cb104a2341c0e38aa11a7a01b43768cc504ee0c1c1d5800b1b8a097c05d828b071a0f7c6e683eb08562a7c37a86f701c602842a885571dbe30fc75181250dd2028c1298e5300bd01b661583ab19fe002c6e28055040634f412f80bb00b2006c4fe881f153601a44a989df13da32c4128828b071a0f7c54f81c71dbe30fc03c8d13009a37341f5842b0142384c1a3806d0e1a049466286ec80f32a7c00d89fd153607a4109406998560eac67f800b1b8a015455082031a7a097c0e380591dbe2a6c61f8ea300d2344c01e838d07be01e42ab85510dca112c6588cc5009a04946e686e907d610ac05180a104a6394c02f407998560eac67f800b1b8a015455082031a7a097c0348d13007a0e341ef8a9f038e016476f8a9b0a3230fc11c86e5196201ac6e68e1307d610ac1a380a100da1c340928755198901ce24f8419083e029422e819480bf3adc7518cff0c621ab412584ab1d560704285805f039101b67148ea3014638741298e311ca63adc75186310d5a12ac12682d480d3006c54d8a9f13fa07a437b405f83760e7c76b8ecb1d9a0e0423389b308ca15fc11e859680b3080c02a8aa106a90156034894d0036207c4fe8edf187e3adc6e282031d4630ac1d58cff0016344c531803d08ee2a7c489805315361b94376847513be1cbc36081d11962143430881730dea331407185b713d614cc00e81470286071c04280591c52184c69e83df1b9a04941f5842b1ca61ba41d880a1092e028c31886ad0956015402f834900561edc28140559c2638747188ea31d6e1ab467f8c2b0c5209bc13f83250d0209d403c836b0b41005e0f180d3003a1cbc53185fb028e05e403683ef002e241450b805480db02740a185190832029400e872f14c60d441a7827309ea0f3c22381970a0626cc3a9899480d3080c54d8a9f0e5e298c152835d129a0de202ccc2b04ee33fc1288d071a36016202fce3f06de0da41da88d1099a033423740558652065a01ecc3f18560eac67f80bb051615dc01e810d02561d42012caa10a321e4a00dc01b0406019c101801b09720094550851907ce047402a82710a6e0eec20381e50aaa087c013806880ab2a7c54d83d104760742023c23b008e038a020cddb1b8a01346e68de3187e33fc61580e700be019419b402580aa080c00d8a9f004a2a6c31f81430b261cbc26582490dee1bd40b981d10b6e0b74371851b00da070c0df83bb04e212e402080690d810106020826880db0a04036818c80d30eec13884b907ce052c0d882630b0e16ac2104055953e2a6c37b86f501c50096101801b0972015c00a8025038601541ec827104f600fc30f40258406006c54f8a9b002a01a401280730d8101560b6805480e7047423c818480d305cc25c8a9b00ae005403988af078601a437686f707a21cbc1438a6503a207cc11a85610a0209cc32982a70aaa082c04a835b05d202c42104069915e01a454d4073915e2a6c1ec8069823a169c1e8815a80bf33fc61582511a0e346c6e2805b00fe0cdc094812680ab053409781b6804b12e402a82a7043d006e00d8aa1129a2a6c1ed8a9e8037080c0128a9b0c7e006c02f809f153e244c0348063073a1d8c25281430a32137c1da8073012633140488d1300360c0c6ed8c2b075633fc05d805f1962094469e8209090e0a2c1c68d070406071c13b83070e56193c71483551dbe3adc751877f0d561da46e783fd0146083c1298e13057d024654d83d104760742039ca9b0c7e0cd4265817300c20b8a034ca9b0c7e129435a85810af205cc01a820080c7199c293822901b9017e54d86e4803701cc550851900be37140128ddb04063a8c61583ab19fe002c05d8d130122156c1dd8a9b1a7a3b7c31f87b504be1b9465881c704a2341c1458d1b071a153c34e8093198a09dc3bf830700b6373421880a10146094c03484ed0666394c031801a80d33a8c04880731542017c69e8c2b075633fc05d855b1536009431f86e519620944145838d0016371412f854f1bb61a7410181c71a0e2a7c0498cc504ee0c1c21880a11b9a344c68d877f00b6028c12981431dbe38a44898e131ca606a41b7801a80c701a4031401b9d6e3a8c31886ad049612ac75581c10a1607240dd839f1dae006c0b5409395361bb2048ca9f15360f4411d81d08037000c00d406d8b6a01b2039c05f004a2a7c4a6891314c6092454d863f0d821cbc3da84cb09f613bc06982e70ac603042ac81d10a2e07ac13987ef0fb2149c1dd8353032e0dfa02fcdc5004a) (q (ReplayFast.packedGroup 6 0xfc1b9804905520a9415385470a521bcc18d8edf05ae02dc4ff85b51bb600a4662869d04ee10bc729849d0e120c7468980e50452089c110877f0102116c008868b04360ed2024c025087d00fe0038a9b153e002401289e7087e0aa437985af008d00e637985af008d00d654d8a990dd90026012800706823adc54d8dc518560eac67f800b017630fc01a81c700ae34f412f80391c522a7c7098913007a32c41288d0705160e341ef83231ca600241aa803480133b7c16b8ddb0d3a002400389ff0a8e10fa004ccc504ee14ac6e68347005a028c70e843f093a1a541fa840b07e638c4154807b006200242948e3d076a0ce401f403998560eac67f800b1b8a00d469e825f038e30fc012800706823adc54d80bb00723b7c16b86ed1bb633141958d0705160e341ef8e53153e384c1de8323007a32c413b852b068e00b470e86fd0012344c10e8444807b1b7c0af4039806a009400384b5054a07740a28405153e0d143f1831f00ea04b201ac025000e2a644ff8547087d00b66e28dcd1bc633fc6158442804b2a6c0038367153d006e3ba856a8023376c71483cd00b610ec6e680a30021005e71e8e3f06de075448485668023387471880098c62123c13e84a105c9001e1018009002e2a842528011000e2a6c31f801b0d6a07942c085c7006a08042bc401b80a2080c00d8009002e2a840038039153600b40128557013e00f427583f512a627f40a78011053e0efc1ec862b062a026c1fc834f04e60d841c1805302e500f64fe87b50c7e2a8400881430a32101c20d804b0a061bdc311894f0ff219241c186c90d7a13fc14f83148073002400b8aa10022146411c83f5023100b655080110286146414f809f00aa0f9c0d7811d0b76067c0c24007802e2a840048203007a014400b8aa100120044101801b0072053c14f83bf072627f40168557000e254c1fa84eb0c560f6418a83f9013609cc1a7838306c2014c0b940079ca6005c550800900a2080c14f80391c2630ac1d58cff017632c4128828b1a7a0e341048d13009a09741918711049e0a5428c8143083600b42ad8edf0aae0e4c75b814f1c522a6c61f84a5038e3a8c3768173198a137409286eb1b9e0d5c10784970092007c22e816b0afe0bec003840c80a712940a184dd08221af420e82b705960e3a024c6eb187e12946588ea319fe01240ca854b00ca18c4003824b08721d1a016c017005a0022025c1430a3201840a087108073080c00480171542014400884a5028614640a7829f00a6155c02c83e7023a115420d818507b2025415884cd0072012c269822108a6046c03840598406002400b8aa100a2006c02ac9fd0ffa2a6c14f8a9f002212940a183d100aa254c1fa862b07060f6404a86b903a2137416280bc80ab0f4438885bf017a0742029c009002e00b2028ca9b0dc900f614f8580805b2a8428c823907ea0fcc08c40178012006c1018a9b002e2a7c489881f053e1294029868f02e6074442681a30676080416786730d81005e101800915362a7c00b83f70d81005e54f8a9b002e254c1f683da802f006c54f805315360744101801b00122a6c54f8171094a050c01689fd007a0efc4a68913053a1ce42fd88b500a2157420c8a6307b616fc167823f002e13c42d886d6807b084c0f4402d8dca2a6a015c73911720f72004c01b04060024016803d154214641f38a9b0c7e1ed40a1881f0dee2a7c239802b0c7e249419f83d10c3a244c40f81430f6a2a8428c87930d6a0ccc09f850302e61ea40e887d90826060438f82c280570e8c29b85510aae1e4c37286b50a0605cc02a89ef0ad20cf405986dd0056143c22884350b5a036a02ac9fd13be261c4c581df066100f600d8a9b005a016454f402d8406002402a8aa1023a071c1f38519005a3b7c61f8dc51d4630ac1d58cff001614dc15a8d3d03ca1d54689825f198a00f41c683df00ba32c403581251b9a1ba41f5842b00c62a7c54d83d104760742031c0a10146094c1df806303f2394c318824b1d56142c02b84b904e217ac2aa82f902961b0c053816918a6165a02fc23b03a1017654d86e480ab2a7c54d86c1003600b402a83bf0406002428c83e7023a14dc097805d03c6006a02ec0b30b1a0174266805e80bb0efc1db805d04da0f62031c4b70051017e0a1881f0d1e078c21b81730ad210b40dc405595362a7c00d86ff07a20742016ca9f1536002410186c107ca146405f855b0512079408a400980122a6c3608a9e8013015400d820300be2a6c37b881f13fa18fc28c8eb71b8a3a8c61583ab19fe002c05d802d1dbe050c0e38d3d04be1b9465882511a0e0a2c1c683df001201a42258cc504ee0c1c6e683eb08562a7c48981e90142394c24b806d12a613dc4ef83430152018c4f584a1038207240dd839f1dae1ab431880a30e1a01fc3558d130efd01b6101801b00aa017c54d89fd005a071c3728cb1185601a42258cc504ee33fc689877f0dee2a7c0f48e290756002c6e28d3d04be02ec128828b071a0f7c68383071b9a0fac21585510aae050c40f863f0a323adc1cd8ea31c261c4c03686f7103e394c48980091a7a3b7c3da89fd0c7e18444f7894f0662188c30b85fb0af21384293811f0f52060417d831b1c3a1f7c03c406d883e105c0d080850d6a188c203894f14de0ca41c5817300d902160a18519083e1b4405287b50c7e) (ReplayFast.packedGroup 6 0xde01b8188809f003408e8184809b15540c280010a76074410c8617036607fa025c75f0eba1b2430b86ef0aa5012651c89430a65011e004855b0af900f601280bf001a129a013c385004e182a006c519001900d635c87971531009608b8a9a804703a437e84970c621284356802b005e06ec0e4401f80921c143b8401980e6173a005c6fd0a3e090a004ca9f15361b0400580070ab600241ff84010231002e00480070ab62a6c06c4007800e00241494007800e2a7c3608a9a800f015454f800700ae012c54d400795361b9471480091a7a30ac1d5801919fe02ec658825105160e34104804f0a9e384c6ed8025078e01646628277009a124c01480470aae2a6c02a80671d6e007c01184cd027a0f0c05a8007153e0d9c1818e530d721834110800b0ee238c4121863104fa00f431483b305fe00d2005c01919fe30ac1288025078e331413b804d0c721dcc3558d130015016654d86ec808f002400c8007153e2a6c1b380470911013e00c82d7000d01361778050804b009454d86e4804b009454d804d00ae2a7c025c3d10032001c00486f706e205ec0fe8523034a099c025404d95362a6437640479542011c03e40258012013c550805500b23adc02b8e13153e0c0c61583ab003233fc05d8cb104a20a2c69e838d04120efc7148e5300b6376c3b2854f009a05dc6898539004a002c1e684930a9618c413e803d0c5238c43b887730d56027c375405b80320b5c0034059877e057413884b904c6054202aca990049014e69e805188b20f32027ca9f0032001c51c80d305a22a6a026c3bb0032001c49d80091c7a38fc1b785dd0de224241418155065e048c02782730a4611ea025c2c702a50106318804080332a6c00c8363153d006654d8019153e1bd40714019953600641f18a98808309f401ec0410079012628e837a807b3a8c01e404787e60a4201ec24704aa00ac0e481bb005e00f41828eb70ad9010626d84ab005607240dd8341005d00fe1ea819b090500f676c8312805f3b5c189402b9dbe0702014c323041d005e1d3816e802300bc54c400b953233140144009953e2a6c00483d104760742004c0091536006454c86ec80131d54008803f1bb6001c01583411d6e2a6c7298e2918560eac67f800b017600246e28a99198a0cac683828b08ee010455085831a2634f41ef869d1a362a7c00b8a9900120104550803f03ca07842aa8046802f3b7c01e81c7196201ac13b8dcd08621dfc050805b014618c413e84a100923b5c26d850b1c26387471880170c5101260e0839f0619011e2ad831f04ce088a020ca9b000e0d9c54f403f8eaa2a6400382d7007e2a842ad80090a0a078454f8913096a088c2a6826700e900fe0038a9f06ce2a6a015ca9b0022001c0158a9f06ce2a840238755153100ae00382d708e62a6c0038367153d00a60e3846080231d540048d1318560eac67f800b1b8a34f412f8e53153602ec00386b5153233141958d070516346c2c183df007e3b7c0158eb705ae376c34e8a9f1c260ef4008803d064610ec658848f038e010410e8e1d088a1bf4318827d05a600a2015ca99001200ac02481e103ca15542594049800e0b5c01fca99001200ac0038a9b03c2141401f80490ab60c7c1338386809329b43fe8a9f12260f443f1816713ce1ddc273818709ca11f201fc02b00122a642ad8505092a063a015caa11536001c49e803e8013012454d800900321bb454c400980122a6c0248aa100962a84532802b0a020742025c5bd12b2085c0e84049800e0024550894315360f6c54f403f9542299418b81fa8073073c0804035895a04c2016c81f01a1002654d8a9f00120f4411d81d080130f8c0048a9900322a6a014c62909b612ac0e081c903760fec1cf4009953600a461f8c2b075633fc0058dc5001234f412f855b1dbe15442ab803f153e244c00387e31c26279c05d893b007200946ed8a99198a071c1958d0705160e341ef869d0646011c75b8341007a0d9c6588277060e373401680a10146387472980351a260492023c479096604742aa40298092384c6e280091a7a156c00389e7153e00fc49d80470dda33143f18913007218fc76f83bb0aa2155c3728367196200a415488251ca607442fd89c90a4e344c61583ab19fe02ec195828b071a002c12f83df0646341c0e38277060e02846e68ddb0d3a10bc00383411d6e1dfc02d80a31c3a00d4355855f065a015c23d800504e605a417a4029800e00242ad804701d62a7c3f189e70636244c29483e1007e24ec22f89fb005234f461583ab19fe02ec3768cc506560a2c1c68e130016371412f83df0646341c0e386e5196209dc18380a11b9a00e46ed869d085e0d9c1a08eb71dbe15442ab8d130efe016c35580a31c3a394c01a404995321bb201ace291c6218c413e84a10a3207040e481bb073e3b5c26d86291c7a38fc1b7836d0069011e01f8009023a001c4f38a9f0fc6244c2ad893b007214dc1dd827104f60d2a01fca9b153e08ec1e881d08073139c0d340358c6209f425081c1039206ec1cf8ed709b6142c0a180ab0e0500a6196889d0bfd009654d86ec80132a6c003800904660d9c54f40118022209c023401193ce00e2004c025000e279c1a08eb71536371461583ab19fe002c05d80090c7e00d40e38d3d04be2a7c70987e3122600f465882511a0e0a2c1c683df0646)))) (q (q (ReplayFast.packedGroup 5 0x33fc6628c3f007e0a2c1c6820907be05dc75184970a32001c6588009038e08940a185c70e2a3adc022879705de01440b5802a804715c43b884930045006602d8109003100ae2a4802a804f2a6c3764011800e009c0088a98804f1bb454d4015800e089454f84170e4d004601e800905ae0052004c02500ca0024006811d07ce146454d8011153e2a6c1e8805e802314dc13c8037004e207c1f380090a6e146402d801104f2089400e835b084216fc05c83bf04ca0484019803b009e131c044838e804f12e42aa858704e20eec0a58026802b0f5c00a804e80cb2a6c3608a9e806f00244f78569006e0d6a017ceb7005d018e35c86e503250126004855b077e0c6415682af009100f6004855b007901862c78008803b1b9400e404f804a013a008c5350022142202ec3f50022135202dc1cb0011012e145820908d900be356802b894200ac017804b039101666628a99004a044a02accc51532009467f81f6809707c400881ba80470044011404180220102015c01100550126008843c808f004420340358df6196200ec6ed0069004602c8047000e089454d851903961bb454c805b00ba0eec02580b900ae062c00e81f501fe01840b680af0022032406381950dca0154271818d04c20d4c2ab8360803b011c54d86ed1532001c02580b90316016400683d70c5600740a182250e5e141c0b98063008e2a6c3768a990e5e05cc003804b00ba02e40c583bb00b6016400683d70c56072c0a18519044a298c0f086d905ce2a7c364806f00920b043af819500e60274108808f0202043c07640638aaa061411583a1048210a406b8422809701741dd805b00b2011c003800d15361bb454c83d70c5600740a18519044a1cbc53187b502e61bd437b804b00ca078436c82e7153e1b2410c80490582098404e83510116018a032c62b00b2146454d872f009a034c54f40638106108202ec05b00b2011c003800d15361bb454c83d70c56089439780630f6a08c424281730d921bbc1dd8555030a090402e831880c7011c54d86ed1532007402c8519000e1cbc1e180b900ae018c0fa820501fe01840578111153e017a031c059008e001c0068a9b0dda2a641eb862b02e61bd437b806300c2078436c8a9f0d920a6c0bd4063808e2a6c3768a990e5e05cc02b800701720f0c02d8059001a0f5c315822514c603fc08082b9013a1bbc3ae8555030a0384120805c80c301640238007001a2a6c3768a9907ae18ac28c8555030a038412086a509f6021a02ec4fb0159016e0238a9b0dda2a6400e8007044a016c05c810b03da05cc3cb405b808e001c2d181730f2d016654d80250dda2a6202ac4ef0711) (ReplayFast.packedGroup 4 0xeec01781e10416155402683a104ce14ec1cc821901be22c408380628017009c54c8143000e2a7c36085190346015c070806103c213f403b80468013074454f86c1034600f454f86c103a2155c37280271532071c0128cff1a2607bc29c8cb1198a30fc38a80531a7a0154145838d000e16a46e28143044a394c28c81a307ae015c1e1862b008a007400482a10aaa013c10584fd1c263adc02382e702920d1c065867f032a0da4008802d1bb615c43b8800b008218a471883d11c51004654c80070b5237140a18d3d0a3200ac00c80388013009c54c802503462a7c3608519000e08940a183d70c561ae4019801d02d60f0c02b85571a26071c67f8cb1198a30fc38a877f03de14e402985a91b8a34f402a820905160e341ef805b1ca61a941cc89151c26002440f80111bb63adc00a802106d2005c3158241011a06141058031082a1cda00bcea30045005635c8007004a089400e8143099a018c0c880d7093e04d400b4009804e2a6401280070b52371402a8cff03de0a2c1c683470d72050c54f8015093e1b2c355851d003e002c318827d001200b431b871b006a02dc2ce403d877e01742c24037800e0072017c1a30c56009428c82e7008e086403b84ff0a8100260138a991d460024017403393de279c2b480fb0ce500ae02a8a99004a)) (q (ReplayFast.packedGroup 3 0x18ac09c813b1a2605243728343006e1bc433f81ef006615bc2d4816b051614e44ef82611b8a02dc4fe89fb08ee376c1d2800b007621640c6817f033209a2005ca9f1222242c2ff8e53008603540114003953e006c10a8003072214a2000c007004e2a64012800900020f5c0068184801300240e88a9f1a7a009c54c80251a2633fc02a80070dca13040f78dc5051608241c683df00162a640128cff03de14e454f83210812384c1e88e2902ed002e00583d11c51002e70983470051002600380b903a203dc3118009004e2a6454f86c10c2e1ed4270800b0aae068c00383d70c560094112801d0c8e016c0a18519153e) (q (ReplayFast.packedGroup 2 0x9c54c8001023a3adc01280071c2605b40f0800f0026089454f8009047638a44128cff00aa0b5c38d80eb1bb627ec31582e7027204ec68981490dca00dc378867f03de15bc2d48d3d051614e402580051b8a394c1c681770d3a1c4c2a580410c5238c43b88571064234a41dc877b072a000a005cea30a32) (ReplayFast.packedGroup 1 0xa9b153e1b0454d8049153e1b0454f8009104a1f644a780271532009467f805900aa001c11280010026003c0f0811d02da04dc7098eb70016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088004002000008008002000000000000020089480000460200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088004002000008008002000000000000020089480000460200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088004002000008008002000000000000020089480000460200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 54, 58, 79, 82, 84, 87, 91, 101, 157, 171, 183, 205, 218, 231, 235, 250] 0x400088004002000008008002000000000000020089480000460200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j12.mp hpred)
