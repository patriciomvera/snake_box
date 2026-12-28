import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14fe9828c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be35c698c7)) (.fork (leaf 0x16224446889) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x104147) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844e899) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1518f2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde19c31827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63d479873)) (.fork (leaf 0x1622b44682d) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x161ebc576)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842f851) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc2a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15229c52889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2b5)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda1ac3282d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4b81f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1962ac45883) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc56891) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 45 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x159eac292)) (leaf 0x16e2cc53837)) (.fork (leaf 0xfa1742a84d) (leaf 0x7))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61dc39863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x181efc2a8)) (leaf 0x10e1bd)) (.fork (leaf 0xe21a433829) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x18628c41803) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14e86c)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619c31843) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d62b4558a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba35462855)) (.fork (leaf 0x15e2444788b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 59 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1546a128e)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a625c49883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b232462889)) (.fork (leaf 0x1021c436851) (leaf 0xb6565234))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde19c23827) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422744a81d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c234467891)) (.fork (leaf 0x2022043e841) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc69873)) (.fork (leaf 0x17e2c4578ab) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x165ec4298)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22c454889) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43284d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2744888d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c457891) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15e6b5294)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2781f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d439865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1887092ac)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16fed829e)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xca18c22825) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3746689d)) (.fork (leaf 0x17627c4d893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e43b839) (leaf 0xce595242))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d62bc5588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1111c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1822844f89d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 49 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1478de)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a232463889)) (.fork (leaf 0x1021c43786d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1776e75cc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c66851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123896))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14c8e8)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c32863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722644b889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba344668cb)) (.fork (leaf 0xfa1d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2bd)) (leaf 0x2023045e8b1)) (.fork (leaf 0x1da1b43584d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c63867)) (.fork (leaf 0x1be2844f81f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744688b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14a864)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0x6a054))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1111a5) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1857032aa)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e29c4782f) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x16ced229c)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3546689d)) (.fork (leaf 0x1762744d88b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19e32c6384f)) (.fork (leaf 0x106a0b) (leaf 0x121812))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1e62d459893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x156ea6290)) (leaf 0x1722dc59837)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023fc7d8ef))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc31853) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1a233c48851)) (.fork (leaf 0x14622c41803) (leaf 0x124898))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x168eca29a)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431823) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a23346284d)) (.fork (leaf 0xee1cc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762bc568ab) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1f43684d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2744680d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14b866)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10115f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21b435865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b635c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x172ede2a0)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432845) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e26c4581b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x102a03) (leaf 0x122894))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2b45582d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde19c2782f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x14224447889) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x150e9a28c)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c69897)) (.fork (leaf 0x16228448889) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c63847)) (.fork (leaf 0x108a0f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1c22844e891) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x176ee65ca)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc3783f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1626bd578)) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842c851) (leaf 0x15222414809))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6985b)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10d1cb)) (.fork (leaf 0xf21d432835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da394668ad)) (.fork (leaf 0x1722a453889) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2b9)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4781f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e635c69853)) (.fork (leaf 0x13a2444688b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc56831) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 45 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(start h 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15aeae292)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1ba1742a84d) (leaf 0x5b036))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1558fa)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239452865)) (.fork (leaf 0x17a2744a81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15224444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x16bed029c)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac31843) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1762744d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x1d62b45588b) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3544a855)) (.fork (leaf 0x15e27c4888f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1488e0)) (leaf 0x1722dc59897)) (.fork (leaf 0xfa1742d855) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a62cc49883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b234464889)) (.fork (leaf 0xee1d439863) (leaf 0x11b806))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1538f6)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e234467891)) (.fork (leaf 0x20220430841) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14d86a)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619431823) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x19631c61883)) (.fork (leaf 0xda1942682d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e25c4781f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c457831) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15eeb6294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1be17c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21d439835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15787e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e6354698c3)) (.fork (leaf 0x19623445883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x150870)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ca19431825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x17627c4d88b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e434839) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b235c698c7)) (.fork (leaf 0x15e27c4780f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 49 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15369f28e)) (leaf 0x16a2944a835)) (.fork (leaf 0xc21742d855) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee35c63897)) (.fork (leaf 0x16625449883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d232463889)) (.fork (leaf 0x1021c437851) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16629c51883) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1528f4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc33827) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422744a88d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e2344678c9)) (.fork (leaf 0x2022043f879) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1656c3298)) (leaf 0x1722dc4c839)) (.fork (leaf 0xce19431843) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f636c6985b)) (.fork (leaf 0x1422644a889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x63e)) (leaf 0x202304588a1)) (.fork (leaf 0xe21b42682d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e27c4d897) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13a2344580d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c457891) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 46 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(finish h)⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15deb4294)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2d81f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15687c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da39462865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x1922a444809) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14f8ee)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda19431825) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021e43b875) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ca35462845)) (.fork (leaf 0x1de1bc35867) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4e899) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 49 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x157ea8290)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1ba1742d84d) (leaf 0x5))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1548f8)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219c32829) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c234466891)) (.fork (leaf 0x14624c41803) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1696cb29a)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xd619c31843) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235462855)) (.fork (leaf 0x10e18d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 47 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1616bb574)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1cc32855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21b43582d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14227c4b88f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1b635c69893)) (.fork (leaf 0x15626c45883) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x173ee02a0)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ce1a433863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c22844f891) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b235c63897)) (.fork (leaf 0x1a224447889) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2d459835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15069928c)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a224446889) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10616f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1822844e891) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x176ee62a2)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3785f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1626bd296)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842e851) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1ea1d439835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1622a453889) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2b7)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3a473867)) (.fork (leaf 0x1be2844f88f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 45 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15a6ad292)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xba1542681d) (leaf 0x87))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa25449815) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15587a)) (leaf 0x1121bd)) (.fork (leaf 0x1d21c434867) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239462865)) (.fork (leaf 0x13a2544681d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1121d1)) (.fork (leaf 0x13224444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14e8ec)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe619c31823) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2744d81b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca31461845)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c728c9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2444788b) (leaf 0x128820))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762d459893) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 60 0 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x148860)) (leaf 0x1722dc598a7)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x153876)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023846c8a1)) (.fork (leaf 0x17a2844e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c234467851)) (.fork (leaf 0x2022043c841) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc5588f) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x165ec4586)) (leaf 0x1822e45a899)) (.fork (leaf 0xd619431843) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d22e454889) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19631461883)) (.fork (leaf 0xfa1b43282d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e27c4b88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2744888d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc48831) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 51 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15e6b5568)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1be17c2d84f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d439855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x188f0a2ac)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b635469893)) (.fork (leaf 0x15623445883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1706d929e)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ca19431845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0xced96242))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62bc5582b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c54869)) (.fork (leaf 0x1c22844f89d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 49 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x152e9e28e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b232463889)) (.fork (leaf 0x1021c437869) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16629451883) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x152874)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33847) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c2344678c9)) (.fork (leaf 0x2022043f87d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x164ec2298)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619c32863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22644b889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722a452889) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2bf)) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b43284d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c53867)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba354698c5)) (.fork (leaf 0x19a2744688b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622bc54831) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 46 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 51 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(start h 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2d84f) (leaf 0x79072))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x185703604)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ae35469893)) (.fork (leaf 0x19226444809) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x14f86e)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x107163) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be33c6588f)) (.fork (leaf 0x108177) (leaf 0x121892))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x102159) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1576a7290)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xba16c2681d) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2644a893) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x154878)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32849) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x18622c41803) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x168eca592)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3446684d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2b45588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4781f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 47 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1616bb296)) (leaf 0x1722dc5a899)) (.fork (leaf 0x10915f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b23544c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1d439835) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x18c7112ae)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21b43584d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14227c4d897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19623c45883) (leaf 0x12681c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1736df2a0)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x104a07) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622b45282d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16224447889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14785e)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a228448889) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x10a16f) (leaf 0x11a804))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227448821) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1776e72a2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce19c31847) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1be35c6789f)) (.fork (leaf 0x17a2744d895) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021fc2f83f) (leaf 0x123816))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15a2944682d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14c868)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422644b889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21d42a835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22a453889) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2bb)) (leaf 0x2023045e8b9)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15b6af292)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742a81d) (leaf 0x6704e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x184f022aa)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17a2744681d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae354698c3)) (.fork (leaf 0x19224444809) (leaf 0x12589a))) (.fork (.fork (leaf 0x10c153) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x16c6d129c)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x104177) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc558a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c72869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 48 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1566a5290)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d234464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17def42a6)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422744681d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e234467851)) (.fork (leaf 0x12622c41803) (leaf 0x124818))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc5388f) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1686c929a)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619431843) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x102139) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22e44c889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b42682d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15a2744680d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 47 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15eeb656a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235464859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1578fe)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e635469893)) (.fork (leaf 0x13623c45883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1508f0)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ca1d436865) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0x122814))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1822844f899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c69897)) (.fork (leaf 0x12223c46889) (leaf 0x129822))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153ea028e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742d84d) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437831) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1662ac51883) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2844e895) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233c64851)) (.fork (leaf 0x2022043f861) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1622bc558a7) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1656c3584)) (leaf 0x1f22e45b839)) (.fork (leaf 0xce19431823) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644a889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1942a835) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1da1c43684d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be27c4d88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2b44688b) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c457831) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 46 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15deb4566)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d63346584b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1568fc)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16f6d729e)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b62744d81b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762bc5582b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4e891) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e23c4580f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 49 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1498e2)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0x85))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc31853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1816fb2a8)) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xe21a433849) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e234466891)) (.fork (leaf 0x18624c41803) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1696cb594)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x17627c4e89b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762b4558a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b23544a855)) (.fork (leaf 0x13e2444788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 59 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x161ebc296)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f85d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1cc32835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2b3)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17e2844f897) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b635c69853)) (.fork (leaf 0x19626c45883) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x151872)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1822844e899) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3646b897)) (.fork (leaf 0x14224446889) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110e02b8053041110fe45a86de887b2f4c5cb443b8dc6046c21ac6ef032510ce5d68b9e80e301c40be442d98b20832213c233025a083a1fcc933127205721fbc46708ca056a1facc2913da338c4f7411b8dc6046c36f43f393d230a21f6c23304590f9611a817c87c7411c573904887bb1f3461b43db946628b40c943cf866e2e5a1e2ce691cf90efe75982391d690ef63ab83088777286465e8a12876b27c461443ada0ea071c83b436592062f4c1b243a99736337c5cf438f9f4a3eea1c3d013038640521c2cb5f16510e0e84b8382868b0d148504383868a427a1bac6e519621b9a1b7ca8f0be60cfa1b5c65b0c2d0d9619b8a0e868b426c0e5909c867b17cc19e43438fee1fd40ae433793860cda1a0cbf718350cfe36f8cc10dc10cf645a865f0dbd0276447865f0d5d006600c809c86771d7459443379382057219ac6af19821ab2199cbc5179e30da196cc2712f233ac4bb430f91d62eb455842e385c630a2185c27d04d90c2639c87ae860f24045074305942e33a450a430397a626a45074301984e24ec5aa897685f7287c17d42ff8836100417ec39f0742056a171c2e313da0bee511819285f31ee466587b285e723a45718ab285db269c4d5815c85d730941178c7704550ba64be8c2685c730a44f4815313d90b3e1cb839302b50b3618e821c859742f48664217842e3c62160c2171e2d0afe10b8f148577085c78942b9842e3c420f2c1e51c5d0ade0f28e2c856b079471542b383ca38a2158c1e51c4d07be0f78e20855f07bc70f42ad83de3872150c1ef1c350a7e0f78e1883e707cc701429d83e6380214dc1f31bfd0a360f98dfc850f07cc6fd428183b637ca135c2011b41094e1008d9e84a308046ce424d8402366a124c1f11afd07e60fc8d6e844b07e46b641fb83f63582101c1fb1abd07b66a8820303da350a111c2031a7d02666108098810f3074043422197a6087e4818ad0843b104c200421b8e661eda10ccf2d120a3cba10bcf0d03663c3a0fec34900820d420fbcd771af202163168085185107ce6fb81b11bf107be70a873f1c2d07ae7028c6f1c0d05c671881711c65079671181bb1c4907766f28de318d236ea071c0e31b9d076e0ed8ddf1b9e07840ed81ff0402377c0ee8d911b4236cc0ed820103e2377c0ee8de11b8e37246dd8daf1b3e085c6c741e19b4a319c6d341dd9b9e361c62e8d8883b708640f282011b4607fc6ca81fd1b0a07e46ba81f703c207ac0f781f303ba076c86590c91a09076e0ed8d1283bb077469041f383e634aa0f7c1ef1a7107ae0f58d4883c307846ac41f783ee359a0f2c20103fe07c40fc81fb1b6e36e46d38da11b22364c6c48d811ade358410d81ed03ca35046a18d3d1a6203bc697421b9aa21b2c6a64219840207fc0f88dcb1b9a36ec1028db31b42364c10bcd7f1aee315c6bc42059b7636946308da68407080c69681ad1a5d080e0f28d308403365c0db8d9883ff07c40fe8d8283e307fc10081f103da07946a98d551a9a35046a18d3d1a6203b4697420183f6358a0ffc1f91ae107f60fe81fb03ee35920fec1f91ae507ee6ad81b51ab907e66b481af1ad507de0f081f11aad07860f581e11a8d07ae0f781eb1a6d07be0f981ef1a5107ce0f981f72192431c68141f783b634420f9c1dd1a3d07c60f081ed1a8907860f581e11a6907ae0f781eb1a4d07be0f781f1218e431468041f183b6343a0f7c1dd1a3907b60f081e51a6507860f581e11a4907ae0f581ed218a430c67f41ed83b634320f5c1dd1a3507960f08d2303ca07ac86090bf19f507ae0ed8d0883cb077468b41e183c2079486190c119f907960ed8d0a83c334640eecc211a29076e60e8d0683b30024655800a839b0024654800a83970024653800a838f0024652800a8387002464e800a837f0024644800a837b00146238006837700146228006836f00146218006836b001462080068367000461f80028363000461e8002835f000461d8002835b000461c80028327308c60f8c3282fb308460e8c3082bb307c6118c2e82b730746108c2c82b32dbc0054157922e001a0a9c911000d05464848006829f1d3c003414d8e92001a0a5c747000d05263a2800682871d0c00341378e1a000a097c655000d04963288006823f1934003411d8c96001a08dc647000d046632280068217183c00141098c12001a083c607000d0406302800681ff17fc00340fd8bfa001a07dc5fb000d03e62fc800681ef17dc00340f38b76000a078c5b5000503be2d8800281db16bc00140eb800e16b400240e9800e16ac00240e5800e16a400240d7800e169c00240b7800e169400240b5800e168c00240b18006168400040ad8006167c00040ab8006167400040a98006166c00040a78006166400040a58006165c00040a38b02002204fc577001102461878004811b0c2c002408386120012039c307000901c6182800480db0b3c000406785960002032c15d000901860ad800480bf0564002405b82ae001202cc11b0001015e058800480ab02b4002405381560012028c0a90009013e05380048097028c0024047813e0012022c05f0009010602d8004807b0164002402d80a60012014c029000100960028025000d008e0028023000d00860028021000d006e002801b000d005e00080170005004e000801300050046000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x168c7cf42a1844a16847c442258432167c7b942198432089415082b91e45086610c8f5c844b165c112859b1dc9165e2ca85991d9d16562c985971d75164e2c885951d4916462c885931d1d164615885911cfd0ac614f82b11cd50a7e0b8829f1cad05c626981711c8910de545843689470e444c78999071a128a2bcc9c30c3a06bc3f4863d06d50fae2bc83ea84af15e412b40898af20222269c1ed050e134c6ea45db875a13622ebc5a90b59171e82290508b87409c81b45c19fa23f922dfcfa51f7916ee7be8f928b733dfc7ca45b79db216722daceb11d8d16c67428e9881c7038c73b42b781c639d20f6c2b703da36b215bcda91b810abe851826a853b428c85440bd817a397a0fcc0bd1cb9038e05e80e31cc102f62d8829d056e0abc05e81f91c2116c61118e4a8b5f088c724426ba14e09aa1a2d0990689136684484d88b5b421c26c451fa10a147a2d5d0830a3d0eb682f83ac8b5341741d644e1a0b213fa25cd05709710b0680282c0857f400c15f4387a0020e1c270900c870f0e1c80c45a79f5a16967cd85a39f0a16867b7859f84323d62276cf2905690ace79382b2855b3c9415644e79e420a8210cc2b909ce13b478f82191e6113b62768f3e89cf139c7a6459d9dda085a283cee905190936773824c89e33b8c11242b98b360ae42788ee10a0e3bd2278c4f11e05166e76585999d6e165e75085959d16164e73d85919cce0ac6729829f82e23902143cde9040505c626e817105620a7c7048de7050d05c60b88e3489bb3744269cda91b7907de69e81f6859734ec0fb426b859609ac26990b284d709ac85d42cb8596137426990b089bb09ac85c43ad875a41cc26e9068875b0eb483e44ff89fe41c426e906689ff0eb483d44b9897241bc26e906489730eb483c42c18582138480842c1870e407215fc2bf09c2403a15fc38720350aee15d84e120150aee1c39016856b0ad415d82191e710aee2768f46856b139c7aa42b385660ad410c8f36856b13b47a242b389ce3d4a156c2ad0566086479a42b389da3d0a156c4e71ea10a8615082ad04323cca156c4ed1e810a862738f4e842f085c15085071df90a862788f0a851b0b0414685071df50a362788f08849b0afc12685071df109362788f06844b0aec11285071ded08962788f048447088c15a80bd1c1a0ab2111c1711c71080e10182b305420a34705420382e238da0fbc24d097207dc1128203044613fa2c7c71d0fce0a6a038c1b306a207f403882d287bb288450e83dd05f5163613d8133041912863de84a08b1706bc03b806e8b0706c42278129024110b6119812d085a109a2c0c1ad092104f6612813d07d90d060ec83408aff1ac465c86b68af709a463e826c834f069463681a6816706dc0594577879a30a22b9c1b311ad072e0e58bec8ae306f448d456f92ee309a2b6c1b70cb115ae4f58c288133190c04c456993da30a22b3c1b50c1515960e18a948ac72604613456192f2309a2adc97b184d15560d8812087970f2c61443d187a230a21eac3d518510f4e1e98c288aa306ec3aa4519835a00aa14dc1b10e2108b61168c2484a3076460d41fb835e185a05ec29b017a37b40f0cde30dea379205ec51904a2373c0f082511b9e146405e81fb1b8236a412684b903ee089410184ff044634ec6268d3c83c336ec6df81e103f502f66d280bd1b4d150e15282728a6f240c1814087810a021a298ce630f8a3992296c45502b514ae3de821a8a530be40a187c10325149e5ab8523964a33b458f44ff89fe353a128c2511bad136626c90908a3f1364847451984a237620fbc1f71af512e625c8d8a8a2300e4022834a85530c7419082a9163d143e06884b48a1741ac5ac906c896b06bc1cb84b48a133f4c5128fd480e70d24039834a8a0f3bcc1008ef08a0b3e044c48f828a07101464983fe8a032d7c1fc8b1e85532d7c61342819442287461b425382de092613d826e840b1d843b2815c84030aa461241ff850609a20f9c16f04d107c65ab830883df04d414781a283d71dd43bb815c83cb06b42e141db8ee21da40ae40e383d614040f281ef03f2384c0f982530492076c0f881ff040237cc6f18df51b4a08140718da71bca1a146bc40e39afe364c0718da71bca1aec6c440e39b42363c6cf8db51b8e038c6ed4249849236bc14081dd1b85094e14081dd04a6371c6ee81db1be914060b88e3c83d7393c726850103d638fa280c1f91c1e0abc15b829d82e238ea0fcc29d0a0209446ee81f904a63722280cdf104a2375c6e78def1bca31ac6f1425183f237146e1820503f707b46d541f983da09246d841ed84a2140428181f903f613fc0f6450383ee35f2280c4b91b1913fe6a685f51a9513c677f81bf1e0113b679d81bd1e79139e7a483211e9513868038a8b2011137683084db20c513668468bb12115134e85681cd215d09ae85a81d9216d094e1248db504d612e40ff8d908493094c26981f70491134e25c8d8e899f089c61244b99b0e190c6c444b580f601ba251c193036e05f2250c7330f6912665928cef1641125e59a8b22892b106c23b44918cba17242e1448d8cb619740ae448b924211fe5998b2288f30c240ae4477926a24ec20044738f66050c084819288e32ad46718ab688d7047409786e088d3279c61441438f5e050c3d9444787220e340be444589b607f2117c22f1849) (ReplayFast.packedGroup 6 0x22862f98a871305134e0f084d291372c946788b228fbf30a435587df07e9222e5ab8b2291031dd414d487d95ae33a456c41f18bca07c417c815d0c7a1af243dc6b50d66203401f8293034521d64388ebd1da1160e0a2858290e31d3c126486f8e9e139a283c74f0a0d16de3a785b685431d3c150486b97461ae223bc395082611da431c72b053605343dd4861984e2a04316485d84f618c242dc0b1015617cc41a48598a9e081a427cbb1175e081a426c7330f8e1eda425c5f3116a050a2f8c9370be215ba32bc6950cad1fae3f58c28909301f407048478c7a1b7a3f5c7eb05c520be6148a1f105d211630888fb15b5210e4e28b968e9f3b7c1498edc817b1d3c05e88411cb102f605e8e709083398c7328c811ca120fe13d80cf02de150a41ecbb10a2e2e7241dcc2716a226542b046718ce219d40ae48398c3e07ea409c17d100201fc059c04f00aa204c0594837818e07fa41ac1db0f5d20ce4e0830690630204103482f91d21aaa2c0c0a90b0120b613e80c704d120ae22e845f0e8d1606102858087a730a41e98c5907a916d62da8eab1d3d0ef65b283bc855b1d842e1424d849a0ab23a7c0bd1ce5170e3a785c290531d3c819477d8efa1a0c2768f68904f1df47b2481f8efa3d8a3a3c0d1103d1cee32f874686832d741a0464b816e1cea310c76d0c9517f63f186210bf91d6e2f5875a8d8b030c362468d950a1a322cfc5af0b3d20965e98b9e90473fcc3b248218be61eba40fc0d302b5207606380e08e8b17ac3a246a5984e1a94235481b94ca1592352c8fd0d49206610086528d0f1cac343481788ae11640ad48158b8a079236dcf571ebd0a7e14f82b1078a1b6a409c0470096082a408cfdd101f1d547f7838680ab014c02b820a809f013c02a820a901b1acc65686b48d371f0434d45f78bee0aea221c08d088605f22adc5f30ab5202e54086de9013297452a4301984e240c18041ab8356313c0d4421f96aa087a402c16902da056a028c20700a208321a0c8c30681200611983e48ff30e542a0852e8fe7184456c47f197a610ca3adc75b0b011fbe14181a48a2301cc288817c8fdb1d3c81847eb8c4e064a3efc61f11c205723eecadb19962b523edc4c70f891f663f28bb317411f1601d81a2829305243da47b9824e0a3c10347ab96ca088208fc8ad023d1e867318e6503be079c0be44358dda10d23cdc1a300b606923ccc20700be082a3c7c2df06a11e262f986e28f0f14fc34f4783859e19e23bfc5410aed1aae61486ab0ad50aee80f86d7057512e628584b8870f1b5c1c345af8db216ba273c68309cd0ab634182ac8efb1a0c15940bd8db202f23bdc1f70d061b6415c42a183ee1b6434182a11f39166e0fb86d90b350ac636c81f705610a7e36c81f7053d134e36c81f709a516c607185b08ef3142c2eb45db8a16176a3b7c50b09c1170e80f85c28ecb1b5c15f47618dae3fe41604755a03e408a3a7d01f20491d2e332866902b91d260a285548e8f223439b403d834600f40d4417982ea05e40ad47458cba1dc40f2474382fe06040ad4741877e3b0239ecb2b166230da39dc0d70bca10ea39bc8b50eda221a39ac9b5136e0572251cf8109463e0a398cc270be62d942b7472f86360c7c0ad472d82d207fa389cc050c451c366d286631b4d1bde15280b904d91b7653d8a548af7031c13e857a856f2ccc59340e38db20adc07186db83ae3942071c1f901c51b6670281351c0d07de165803f03ed1b5e7fe84251ff51b562988e3e8da704cc0d146c9818e19e2362c16d0d7d1b0620b840a8ce719cc33b815c8d7f00bc28c46bd81f6040437040ef81de03b436f46bb8dca03e436f46b98de21bcc61b46ab99720ed2353c1930bce10ea352cc2716be17cc0ed862c8d4713ac25b446b984e2d7c2f9856e884b10945378c2882330464235469f8ab214ba346cbcf0d191a6e3de8192823f1efc3d94119823e046437041d79cc6075c73245638ac6309a174cc27130e0ba234cc2fb07760c1447d863703251a5e31e815c8d2b288c31b8a148d270a74157468f8266081a346cb5b068104961da812507e51a2673187cb1cc91a1e389829a88d711ac2b446858536057207ec0d7016a03f423946839e360b9c78e468181fe03dc3704679882e1002174c2e9184d158e4818b550ac519be07e81070dc10ba63378ce5184e17a45af82e88cdf309c2f48b5f0ab5195e17d819311ee286232ac0c7082e1012329c26718f609b2328c6e9197a1b8a327c6ed0c6e1b92326c63d03f5192e3b981fe8c77223c31d4649932e264c61b4647818203140ad42e791da0b9c6144645898e190601d83488c7f2d245968b268c771d6444346398b96079231ac76b0ece0572318c2a304e518b62b7855b02a211ca227c44f089a056a311c76d16be2c7a30ac6270dda1aca302c0c70c0918465718ae50325183e0e98039034d182e3b18b35165114b6229852c8c1305042aa460788c611840ad41cf839e074c0be460585460a0c0b182728bff2eb45cc45fd8ce207ea198c32f0662056a2fdc8fd0ae517e6815903c857740847ff82ba8bef3f647f545ef9f5e3f222f0cfaf1f8517767c38f9c89e33d6c7b844e789e2139a2d2ceb91d99168e7468ea28b433a3475442b1856239f22cfce431cb5166e0b88e548b33390c72a42b98572169c7e242b9857216947d842b98542))) (q (ReplayFast.packedGroup 6 0x1a7c1ca8c28928b2d544a24c3b9822128a61ccb55163d30ce17e87868bf724cc2fd49e9935227a2618c25d041530be3b68b7a985b09ec1394c2b8be62d941844c23807e1ada610c0330f35307629f858c95a703a405a80e515a52626446898896fb029c5be4b8b88b62e2a4f0c1eb13c125f6054897c97bf1f945ef4947814a251a60cc4c714751f664d487d8982b2e7467c8b988ab7156c6134c13815202c41e7cbd3079d304601280210f41125e3ae849698171acc1498976936b2d544da4bfb97622ebc48887b896cf2d545b34bed968e21ae5d3886a97d703cc1a14be997a628625f2c643067d2f8e54385f30cea23dc4c288a097bf301439d46858e561c5c3424bdd96ae2a7e39c8b7d153e2b62239c33f0c6e11ca5edc8b70d192e2e2ac87f8865b309c47b832d0ac2263c1a8484581d2035c5ab88448ceb10d40c986370dcd10fe2f58675087d2626447898917152f5e61482df0f1e02341e94947984e2d544a34bd5985215041ca857697a3131c516497392e6309a452c8a518492f2e5d8854117392f1e13d842c978315fc35b86b1010a10942bb417582ea04ac3044ba984fa15044184b958a821e625c7cb6511412e2e307817c970715dc1a4808514bd2df639c868487af01fc02a83d696f72d5c44d4b79951629fc20249e187f227825bac39510852dbe2ac8c2496db1d0c4ee463b916a18ea5b5c647080103be32180ee939f0bec4e7819296d326a43f849db85da276a04ec5c901392d9e4908b3312912d864348867163d2d667c78ac896a3248415b4b4f8a0a3d5a4a1c41b12852d3635c86e895a7189c5694b4985f61f4414046d3851e1b4a405c5f310151cc66138903150e1cc25a1c5f302352cfe05b8aa2965b0a8c1244b1582de20da588c8271ef12c3e0b7882c8d0b18d43424b01863a19124a2cbd312892b2e56582ae871b3d5c5188a731f023e0c1c684f095ff03e40c94af99f1e2b0a57ac3950826250a576c39f07421d1c5354ae98a8202041054ae79f9a3f8256bc169146d2b561ee85e50f652b4e0c982fb0ad925f633480a512f92b3e09b843c92eb248c32e8974959b16dc3be4acb92c60a72564c94f0b7d2b164a78fb89587253c7db4ac1817a256255fce6f12a117ee4d385fa929711ac613468789b6252a2f8c5f1184d1606052858080cb1d5c343405780ae019240dca77103521760b1885c92e725cc5554abd94ca1cf2555c2fb0c2215c40c94aa5916a0402551c0d713012a861ca821c95372ccc4758ab0928f309c4818946952b18dc2b64a938e72163a548c43512fe10ea547c53f0d1d2a361e285a0950b2fbc5d48b9e92e31dbc25c897094eb309c1fc8a7494fb18f41ba457191f623a42b84a75984e240c2354a739f1a256a537c64306dd23260b088c894d7201413448f995c623e456d4a679812298e49a8b1e94bf00fc35749939f02264c7c1438d931e0e3443789eb14b727dc2d249cb93961aba52bcf75146123c601d88f0949b3b542834a419cda254251dc4db164928de093874894633e2c4ad4a2d80761fba514cb2319aa2c9a504c20918da082a502c8b5104127de1e285a288f3076c23c49ed84f6058c0d549eb9cc639943d081b7029d27a65d68ba093cf0d44627834e8c17301430549e18ce205742f681e493bf00c428c49dd817209f42a149db82ba17f631e85fc8203309c08085f3150e211a3eccc0517a61f624ecc4f112cd251e1fc894693ab309c2f98cc1150e275432d86a493ab18dc37049d38ef614242fb49d1854a033c13346499f0219247c14657950e195a294c52b0326179429449cf91f60eea4e6c1930c22053423849cb81fe1aca4dfc42514ba10022fdc8e10bf504060808c2692e3176c28f8970936b2ccc4908b2893472a2412849a1934a24c24cec8e91175266647088ff0ae525ee41787ea829f1f2c3e981928293053c0a4485b984e25ec09b885a931b22d449749898526223c48a4981886a192c2f2897f997a1ba24bec5e3102b07ac40a815c92f7309c54385f30dbe042c080c3f912f503e607c81010f6525ee61385f3150e046c352497991a224ec3594977901a1ad42ec81a292eb17b431c4973931e064a4b8c96312ba1a4a4b5c5ab12b90a7e73c870d053d259e46a85dc8b7f23542df496591aa0e3a3bdc8d51cf21c343a7877a8b371c342cd43c59cf20f122d8ce790b61258e46b834492bb235c1c1495b91aa3e824acce791d05254673c8e80929f23547d1494b807e1e2c0d143858eda2ccc6028921070925260f58b28926324d44984947984e2a1c2f6856e928b240c56d494388023194204483993fe20e24a0c73315ca21f249dc425069124de094855488d72a1c235493194ba302433686dc925f197c543864f0d4d191620d8644922f39e446a870d1ed60a8248ac12d0356018410647c589b62cd43e24911975a020461449098be6046c31648fd89b62c82478c4d5034523be303852e81232a043c44065812201940be48e38266216246bd09317c2425246acf9711aa3e5c4d68f9891ab30a41cc8f9891a31acc65786b6919304a43044741984a3a7c7558740918b031c20d8400918324c449b815c917f00fc1a448bd8eda149a45dcae3157122ce2168156916316944374157900205f403f820e82a305440ab87dc915f0a94067865291570e8c1ff48a5900208ba269c70d09a5) (q (ReplayFast.packedGroup 6 0x22633e8bdf1866006462580ef18520c84023842501a630144aa809d03621fd43a382cf182a019c5d883d50c7600944f28088813b301404e87f702e9022622189e6808f00646028047176230543fa87f7011205d61fc8c268113006460280471762220c04d8c150fea099412e8b69104a03bc6248336808f006460281cf04ba2f7c023813d040e021459980890032301406382650cfa026c5948c0b17a62d4c5a3886b182a2e7c43287f5066e172c19a413d82ea2ccc09a830f01dd011e0448019180a30cc131867d008e20ac09e80ef13522eb42ff8433110630944368be1178a2f3c58f8b21028e133c5988b2b0f5a190c5a6413d8032301409e81cf90f21dd43bb83ce827b2f7c0448019180a011c415825d018e19f4103808504ca026c590887b16561a1c357885f10ca3054435868d184d011e04480d1003230140638c3317be099433e825d16d22f4c61480ef082601441068207010a011c43286b313961bb43088945184d011e21e8c130c9a210c0f5809b027a30940d882330052011c5eb89891705026e25388fc8113006460280c717be19f412e808916d22f4c5a980ef040e021404d813d10ca0cd435989cb01e21bb41a183370c2224044128bed15b504f6602809d879e251a04dc019180a2f4c05380ab01621fd45ee8c148113301441588bd011202665438c26811319f41318019189612145e9848906423014044843d099e21b432186de8113309461489c504ba2f7c0778207010a0834028882b180a08cc0238445184d011e0638c3300ce0b7c3a3817d0362279404e8336804b0094010812d039e27b200cc25d17be30cc00c8263184a04f409682330a2a083200cc019116a19f40678b3e80332f7c0638c25003206f401183d71852011c39f80890472022c3998192808f031c0678019037a0f5c61480d301a20fdc303867d008e064c613821f125e026454388b90c9d02665e4887310be21dc4548615157a1262045c6271529022606780d104c608bc11680990a2a026c0448c30808f2b945ab887c80330f5c023817d01a2034c30380cf07ee30cc13282630cfa2f4c31f89b50cfa098c1328bdf1866031c06980d1019e0f5c023817d17a618fc30383f70a2a30c4043808b0032026411788f8936b08b447cc73f16ae278456c88f88c7f30940da8c290c0e08e44da88450c7d27960e989ec8113022404349b595c62b9430884350c6e2b4a47ccae31369011e5e980cf0cfa03440698607036e011c45a8b57167e1fca023c047046a3092023c73f17be098c12e88f90e7e006c1318047114923e610585150459219e47c892e87af2f7c12e8541072a219c02880590e8e019c20983d690cf0344069860717a621145ab8b5b01a2034c3038bd3072a15041fb886715ca2b6c4818c2690cf033c06880c704ca19f412e84351452031c5ef81750cfa097443388d1010a081c09a80ef13ca2a6a514c2df17d60c840148a2916c201643438bc097d70b7c2098435184e24bc439885f10ee12645e084db117d219e43388690a452d6e0be867d04ca30cc06780d101a6181c1fb8b5713c218fc06789b493c321cc43b8c39164926d657287a9925e309a31fcb5710fa22d44a087a9152103be33e80c7019e016406880290e8e019c07780d30c0e0fdc5e98c27185223e45aa8903043e2b6c0a58413125e10d45ea887310be21dc042849909b63132077c0cf00b21d1c03381b301a200a461480d3059e2f7c131867d04ba26d44158c27180a2a1c096863f150e30145d881f5104a30544e1886d0fea0d0c17580ef13c118fe2228b3312422d4431f849916b621cc44181eb10d62faa4dacc0500b21d1c03380d1005230a406982cf019e031c33e8bd3184e23e410f8945029624bc21a887310da217c4da8c1517962a5c5e08413093200fc61f44459852104c1e989e7011a30a41eb817d088a1db424c4c3f894e0d2261cc4db166a183a320c4db0c8130ce61988b50eda30ac6134c33819e19f45524beb8c7a1b925f1c2df13cd2d4e5ec88b916a6268a0bac0d102ea034c296844f180a2f4c5f189c3138207ac613821f0e7201b25f1c52d180a205c21e88790fea1fdc0368c2690672d5c4a046df90662fac36f406d87f230e2014c06d0052056a478c13311e125d63b682e996ae2c7a0bac1750642309c18e8c050eda30e20bac265184e05d44ba82e910da21e41a18c25036630fc3a349758eee25d2174c175019e19f4174825d0cfa3074614817518a230cc3a381b3180a2d9e6138b6685d3309c4908aa5116a1db41748b5f0be6218c5f14c518af2193404288e28c9b270c3264175983a30a41728c270cfa033c20984d5069200fc62b8c510fea278461281b30e8e05d45524c5184ba19f41328c1d18a1315e12e8265183a19f43fb8c51980a2f7c39b80579852104c172854f180a2194447858d09aa04cc01e847b00ae0f545e98b74989b308c4bc4c339192309260ec7d902662f4c61280cf01a6312c132867d04ba307429f8239040e02144d48a9518662d5c45a8b3f1282273a619c58318652a563768a231529312e6028b6898931d143ad803f034530fe49b81750e7e17cc61f4aff90962bfa405c8b50cf6202a610c033184214440d24c478cf62a0408d4c4582da20da47ccb5511f1310e0408b9498830c744624c3f96be1eba441c88310f2305261ecbb1175a) (ReplayFast.packedGroup 6 0x2f4c36e8bcf0cb629d21c8cc270be62d7c4d4890317a62a1c1dd8561150a195c36d899505010cb600c8c27150e0cb46128b8b003226a45e98731163210ca196c6a30e6214dc31e83f880330cb46148c2707221db460284990c462cac00c8391065a202c6144019927224cc45a865f0be60d0c602865117b6006443584771829202e6138c050c4624cc49c834306421db424c8b5f14ce2bd460a8aa710920f3a1c8c32d0722309c48b880b0be622d4623863d184e2a0445a89350d49110e31b86ed0885281661283bf1d3e3a246dd8a6b116122e64fb86d5117127568178bdd07c6171c5f5494ba05a2f745f18867169d0e461968c29003228a419680191852309c5af876d180a0b344e28391122f20fc61243918cbe28145678aa4871b245c3448af6808f3dac7ba8c27008e0e32196c391065a23de4578c24865b30a43308c2716be300c61980ef01360aa40b7832c90cf0f8c826455b96be24d46018b35067504064ea81008723309c60c8b5f0be62a1c1c883210636252c2ad88f718621dcc0b484730e8e20621c8cc1918522fb43318c3301a2219c61c8c27185230945f680d1150e2bfc5af85f304f6104c38b8867100a0b641e989e7011a304c0c588b30722240c2b04c3184f609a412486630e8e06c46184c3987262012619c7730ed20924618c2010201304e1a481fd1825219e6148c2718322fb433185f304920804433810095ff05bc18e84c7185230641964863984a295c57f86d511810cb66138b5f0be609ec2098a8704d2092433182010202216c0d8876910c61d1c54882d90659306607a8c28982706244594c0b966a1d7459240f5819e302c18d86530a2a143c1cb80f50a05302e0678bed8826087420083930a2924264848c2697c70f8c5e84bcf984e17cc5af86a317a6240c5438a750ac229f40a8843483e709ec0f94a57952a3092514c31d154127864408a28923f199c1eb46db979e0d02282c91f0a0a278234bcb5914ae141628286da86cb2a1c34b8364969f1de45f144a79ed6309c2dd8b4f094d2fae3bc904d17c72b2c3b7896a8b8f20a42e34bdd905241025e8c7ed0b8d2e0e7e68fe28ef341fc3bc496ba0fe25aa3bfc77f1851111e0568446918322a4460480992722022454c84111512df63028c2496d72d5c3b68b2496cf104c5f149e193c225f25b0c2830f8927967b58c2716222be45a789e48933301424c44eb89d6116c0b3863e96b717fc5b54b4d85fa1e1a596c01910b92bfe5468a948dbb240c5aa8adb0296087a336c66d180e1b724f2cf5f13c92bee2ff82fe93cb23fc4f246dd93761b7257bc8b911623d5c4ec8c3b122d2b4e45a8788957b26a45d04a95877e21d23bfc0810efd212605588488dbb298436e4a6b83c222e208dc5f302361e22531c65f0875250e18e89428c7f131c31f4a5793c2251a514c841067a38fa4f2c98913c33dac7ba4883840222d413348419106290455f884108891f6e0b18b2c80b72f4402d87da936b17c42a8498f8b62158a4c4cf91158525f67c88ac4928f3e44564491f9f1e2b1247fc8271ef5129e40f84a691f32b0474a48c1853e168245cc29f0b4522a614f8e929107134c2cf488189a616ba433c0a7016202ac5ab84788c17201430544478162111a424c0b116f90ece01083b2907b2ccc320478788961e1a404c0a712f91eae5ff8b528f53029c4a3411b82362bfa3d2c6f510391b7648f86dc8ac716d42b14775850607ca2b1c56315991c5e5af848a8b0324e42c0471382f218c22c0c5ed0b011bae4818be88dbf1d9c45a8c2a8d471ce43d5468d810215043dc468785ce23ac580421d80260034167821c8d0b0a045f4463f863a12da305c58302b517fe19087308be308e461244438be6110a2b7c10310910cf672885310679158e3a08a4c8a2b09ec53543b38036008c40943b187660ec410344b3984e240c5b285f0894f16e47b58f7888d7240c5c74447984e2a0447f88c10add1116269859888872a1c37543d7934a202219ece591481073e05380ab01621fd4342417588b61f7209ecc05117903be5af8a62813b2bdc57d8c36811322b44618c36808f309c7b5850514ad00666138047019e0064436892f11ee1fd43fb83f908d500666028c25013a00640ba80ef037a033c5438089013a0994131867d027a190c19e417597a62e5c61e8ba0827b27044e181eb19f23014612814705d6133c41e8235116a221c5af8c19131103be0678047131902760448047019e2f4c613821f0f4a219a044c0cf116a011c3d4867d008e033c04e80d1184e2a945af85f3150e0e1447b81b10ac21d1c397898f0826022204ec8b5185226a45d6882f0f51026e26d84c71135011e613809b0032099433e80cf150e17cc45a833d0ca218f40238321063a1c4a023c76d013a301428087f5008d02763b688b501d603945af8aff098e1a8a04dc94116aa309a044c2d913cd011e38b872b11010066067808900322d5c305401997be027400c813d184a30cc0128265180a022443c809b0c1e011c212825d12ea2da42598c2901de055c011878f088e309c5438562827b2f7c04e8c33004a022402384250032301412e8c1517622eb461480ef13ca01440be813d0966129c5eb8399087904f63898c26813b0064602867d04ba04f404e8b330112301443c8b571651027660a884f010a19346028c1316cd)))) (q (q (ReplayFast.packedGroup 6 0x9f4259855a808f0c741c880470232016c23980c7161e197c6148687175a26fc17981ef03250cc61ca85110662309c2c585f3150e2f920f7cc2908e60f2c06dcbad04fa05bc06d81ee85e730a431382f3023a11a20f7c03b03dd0bce376812506ea2a2c52288aa83df267417984c903dd04660238833185211cc5d6805b161e197c0b780c70a22188420d8c4109d62de42538a4b0231011e239805b161e031c221883301d6197c31084eb184e2d5c0234443874611cc6148b0f0cbe031c28884430ac3273c5e940db8ac2036c547439188e6031c1c88511840222d418543918a22016c23980c702de09f432483908a23309c23980c70a2205bc13e86490ce62a1c2f982f9188219b61d18c290f7a15be34c8bd28887110c613451188e60f2c5d48135072a09f4574805b0bfe05d65e986c90cc20274308851111f605d43ee87f916dd144634d81930e6626d202dc47300b6033c310864d184e125428888c50a060c6c2b7872f111620140938b608adf033c326841b04fa01dc2c580e70ab700ec40e451180b6033c310864d184e12545af8b1f04fa302437b8c2480b7193413e80cf08360c744a18c2700b619344a1855b184d016e0b78b0f0076131c0d2805b0ade144433646738ee61d64416464d8c9a19be1d0839f100919364ee8c248c9318c461244a382fe20b432480c717a617fc2518bfb075119260bf882d0bd3046c614458184fa2014478456189821b4a29bcc29082e1dfa282cbe10ab21b7223bc5e50d0219bc2b343cb88ee14141ca8c2916fa14dc6138731126624e41e54505984e031c282453788ee309c0638c450e5a0bf4282c4950e61046661385f316be24d408c8860870b031c1c285050ee620da282cb5f070a1dd42454477975e04045e9847714e9140617d86fb0501128e4dd8500823317cc2518a43023114064e28678808f22d402344b38dea2b4a1c8cc2716ca0e42253cc2716be220c4844447909a2b540c94391984e17cc53d8391077a111c0ae8673108d128e5408b4288ef1fa44e18b9a88e711dc6128b2d08e511de61287db08e70e3400c43cb8dbe276a1c8cc2714f612ca199c0b1015a0cca1c6c579020229d2199c3f9133108763038ad6839f039407a414988362d6a08fc0d10439046e5e98bad13520ea2080c769152503d605a80e9067d027653f864e80e302341e54047950e046a00ccc27008e01c44048019013a17ec1a1409d80e2035c05b8047184e263400c8bad008e301455e8071184a309c2f480b70eda2d7c07a8c27008e309403888a7116e00645d68c05157a1db45e2883f09322cac598873d05022994382809c81eb03e407e87b30fa21f3441f849916622f6c5a4881b066502764c88a770ac901c60238c2716be01c432f88b510b6309c00c8047180a1db45d68c2500e22d7c42585f3116a197c39b8abd1122027407a8499165622d432f85f317b619445e286b881eb2eb4602865f135230545488b8b105d027623b8071984a011c602876d184e006403887f70fea20fc2804071980a1db41548bad184a2d7c55e80cf054a26a42fd89a1182a2bd441f8c2d163e05b40b4893905fa26fc4bd81cf0a021d2c41c87de808f309423988af00e2011c6128473184e006445785e917de2fdc4d48a870bf6240c3d4883b03e222b43424047984a11cc457804700e31dcc58b876904920804080404780e23ea47448e511b7630942398149184e006445781e11b9e166c76483bf1d3e27847488ea710ea22e44588f61008e3ecc2f9888111f21d0452689e518063fa45f78bf716be41545d6898f094e25947b587171eae03d404e8c2716be125c2c08933023e26a45c98b890cae01940ae848d0945027671f838d0bde2e0c4118509135220bc54385c110220ab419f81bb0d12050c10088ad049205b40b4809d13a627545a68390867f064c33a86370cc6206419f44a38c3e1932239c019175a01c46138c2502922d7c2518201054a17cc4d4882f0bf62a1c19f863d03b620d423985010ac204dc50689e8894701c47d48149184e2d7c6058e3f184a3a7c5a880f520aa09243b9816d02d203bc7f4839100322d345b44391a05236ec4408e8911f227843a08ec9149a0efc7488ea710ea279472884451eae3d7c0238fb300321424573898f094e25942e08823055a22bc6e781e1071a17bc408902d17ba2f8c43389710722113e2fb83b19f7e17821c8d02d0bf20cb61f1904a8293309400c8bad00e2309c41f81f304a6198c10085f316be26a44178a911866050a07acc25115e11da038c019184e0cb40388c03126a29ec2fd80ef123e076a038c07101ea033c23b4071865a415407a866301a2034c06783911c7e01c46138b5f1866122a038ce891b7627847488dcf1ca207842cd8ec910c628147b08e9f184a0efc023838d1f6a104c6138f6b110223e43a08a4d162214140a4898f094e1a5c2f98fe90032142454385c115ce208c156807106033efc7e340718a122f1c13d8811129640a4180854f05ca04cc26a860b089e0ecc1d88070872303d400c80d101a6309408f81498a8215641ca88ee813b2eb47c08f831326128c3248997066602740a48a210395047e6138b5f0be61d7408f839081eb03d429b438d9eae3dac6138e51071914de613827b04d22fb4329816d02d20804167872f0a0629bc287439189420e4223bcc270d46) (q (ReplayFast.packedGroup 6 0xb6c1694709883a104c38486b28f8b26440c947a9936e187c30b42278e7e190c11347a5887612321f6cc25027e0fb23bfcb2119a62c9a021c50102fa010c2c041a582de131c0d2438b819e10c42014389846208cc11b817d07120e2c61a47638976130c61a475f8836107435a475782fe0a94133449d8a8e08dc105438b89760e2c1a8449b893612740be40c3817e030c0ad44c5897a131461a475395160dca2c3c50106950f9650c8587141d01a6113822b00d20f92380c7030e0a30da37fcae515c22b7c57181930dfe1c0461b475196661c2a3a6c20918aa0832121ceb304863ad2398c61f0d5d16164e485848e4f24940ae471995de2bac61b47138e720572388c66114a91c3e3db8cb10f691c2e4938b20879b153c1e647098c4e30a2316ca830c591bf665986e88dd72f4c4e086dd92020eea369c2c305a20572362c75f0e361c42316c8c30c591b0639c8ad0843713cc10d4587823a161a35ec2a304cd1a96823904915e22bcc0c945bd911e16f234bc19311ca27c2342ca7f06091a062018c9907fd19d65708adf186d156e3ab87390ab518b65fc8c1a8c271d8c6028b248c1b1c840c946038fc21c42300c7bf0f8630da2ffca2f186d16f644e82688b67285c67c8a108b0f001c0c9423d9d6608f475a4585938e05722c0c371191e0db22bac2ab04e1157618c831302b5156e0d887e70e321c42082c757020914364c38985032514162ae8c24820b1ce43884103820604140be439d873a0e6c0ad450186ee0df40be44eb983e1c9a10dc4f50435132637d86fd186d12ce4738ae31569129e4738ae31235128e03c806e892b300c58f400b981e002a23bcc0d001511ce5b9800a88d72dc400540079232001a223c913000d110e48780068883243400343cb9216001a1c8c907000d000e4698002871b233400543859196002a1b7c8c700150d063a9800686671d44003432f8e9a001a186c70f00050b46385800285931c2400142c58c26000a161c60d00050aa6301800684af180400341f58b7a000a0f7c5b3000500262c3800882ab161400440ef8aea0022073c50d001102be2208008800b0c34002400185a20002050c2c900010266162800880d70b0c004406982aa0012031c0af00090176050800480b701ac000404780d20002018c063000100b602e8004804f009c000401f800a007c003401d800a0074003401580020054001400f8002003c0014019803202640168c2908e6011c6138019150e197c0778c25184e00642398c41018e0c7420d8081023e039c167805b00620cc4569401988e62c5400c40ef8e6224d461340e788e601c60088017065e1e0a02dcb6d08e5011e02384a28033011c00c827d08e50066016811b01ce080402d8071005a309c00c8c2b0e6a0ccc1b240e788e6028e063826c80e311cc3b9802d00db02445b4405b8af611ca016c02d184e11cc1c2402d9852016c61380ef01460e34614805b184e03bc239806d03de07d4093828f0102108c1cb83930e5e0b3c32380e713be013c016817d05be01c45b340a388e60e34040842304ae301431180a3064220f41d58a0884af20dc23941ef88e60a3c3e280a3106d03be239805b106e016c6138473018e024424a862281cf11cc147803b018a0382036cc2900d9028e3b6849880b7028c073805b184d039e0b4816d01461dcc2398c29059e0aa4462406d80da3092051c47318520204211803b180a300c06380a302da05a43c182cf0e5e309c32a858b0616190c073820106dd006600c89030c6e2a1c181405b82de016a051c27d103901b61c68bc680332f4c1c6809900da2c5400c406d814e02941fc846b150e02a40ed8b6500da0d0459189a90dd62fbc0ac8a1d1442022450f844705010266023811a81233014416405b8ee603ba023c04701460fac02d82570c7a18dc1e58c2508e6031c0f7809908361444051809109b618141c88439816e035c2f28a6287230e4461284730c0a2d5c06386210146212c613439192e60e441a543eb96d630121c8c3210d49095e1c88c2500b611cc06380990c4214440518091087e095c3d58b57060a05245118a21143e0fac21bcb2b16621cf4302884d032614041ee847687d7016c23980470122028c06385110c4207bc04c8c2507220f2c21f8257060a288c50f83eb07d32d5c20d827d018e004418f83e90e2601f429485810d8a05b42fa8c2105f2136c35e89cc87d730bc5b58afb043b221435d82fb043a20ca1f4c41b0662197c1ba43cb807611ca1c8c05b08e6031c04c841b0a22028c006801300ee0e842c585ff05ff0bfc321867b0dca00ec198c27d0f49095e048847304ab0e8c4d282ed118a06c439741ef808e028c09e4149943a29e418240a380b611cc063857b0616080413e872d15da309c5438621184e2d7c2f98495039e18b2048c473079609f461483950a82105c0408c430a6e0f4402a808302fa024404fc0371039024604f809108e60f2c61483950a6e2ea403380590291027e23983cb04fa30a46218541072a105c04083d100aa14dc041817d022604540da8ae9013e031c02d87f901460246239805b018e1bd433085110122309a051c405184e028c21b843904ae0fac1f483db0be2141412a4047808e11cc063805b0233144459f865f161d011e0238c2708e6031c1ca805b07961a3419886c11516020420b8b0f0cbe) (ReplayFast.packedGroup 6 0x2d6e218840a914f03444534b5182ba080415282a30bd6076c0a187a4969f09ec1054b4d8582175a1f3c3e70a1230a25a1c02300363094152806887cf3f4c1f38fd496732eec44e48db91b615ca597c8e10ae524ae7c08c971f051c9e4958726965b1da4582cb5716492bfe5ab81db163d0236046817c95f73a9c75e4af796962d7414049bd937226f40ae439b87362bce16c83130d1d2bc65d78a4281bf0d34645834a81bb037c06e820695a7021410449099212155227ac4f509d22f4c56d4acf975a2a92557c50106992a9e446862b0d5d0db61b6837109ea24145684aa59566331455c4a818a020d422c3c3170b0d29ee480857294eb2ebc5d04037806e0d2a538cbd3174129be20b83990809299e10082a50dc9298e33186b293bb04cc476c03302da068a285cc29176623b214ec50b2082233c433829c8daf142c14e44d98a161362160c6d70581086636c868303ee08647bb45958db207dc2ca8ed289db1a0c27641f98db207e2111c6d9044505c60fb86d902e1089636c868303ee08922aec1f70db21a0c2ae438d8db207dc1c645938db207dc2c945978db207dc2cb473183ee1b642ca8ecc83bb1b640fb81dc8bdb038c2f643ad8a160eb227fc50b09fd175e80f87308b5729c444e449f854a127a270c14704590e3e614815d0e6a23741f942bf8cba1dc431c42b58ad633842b442b3975a2e6a146c37d006e0d3a10bc6830dae407c2858c251d3e0efc2d18ebd09223b5c146821705660ad47b185bb1ef20e3c7c786ff1f460b047db87311f961ea47f085d71fe60d1415f89dd204a0e0c81885ab207e41342704a438c222ada51cc9df02b928d60bd8a2f854609ba512c8e9032528466018b9e86f70de41bd8c3493e301f411a820e8407153c10149ef8fca3094151827093d320f47c74923907a3e2a48ec91d124605724f2c9211645277e5d688e115612776855826a9237246c61449db82de275627484b68cef19dc4e9c5eb03c911062208ad8939b1c8c46f8ab092972ff44a549c998062e824e3c6ef0ba6247c4daccb70d6123b661488ed0c560fca46cc90315b911ce5a3847315b51cae16e868e8e2b05740ed872b0e291a3e17a88b8855300cc28c4107820e0aa4356444188822b422a4c8d90ae513462a588ca8407020434741ed89a2152446541dd83da077410149b39f1626be7af8f7493430f742b28c36932f1ccc56c83330f6d2656816903a8fa723ec0c942cb9cc61f4c7324185844639647368e6f1cc616640c281e1059607b2089c11302f9264e4758b33065d264646e857293170bdc507498786560c940ad49859432047450749738e462b9455741178222045c0be471582ba1c5414d49719f963f820b2cb0515fa1eca026c04d02c90bde17b88b88297052c3db4819a07e4132157c81902f90a762eb84e1068a16ac14e8383055d252e5ae8250880b101464a840092873a4475345cf8b9e0572197cab1065e2ae234bcc2905c60bec3148696923f174c37786b492370bec0c988e5118d23be59988ee923330a44758bbf07e5244e26f84b6921f29a42ea890d8c56225c357490b853209b2484c73f15a123be30888ee8e13106c37687088c6b057431a81e4920f05ac0ad4161824e05842aa48f1869632341a748ef95722adc47388d38e46064a41dcab7088e2ac23b3c8df0ae518be31786168e530b6445c4165805e03140b285188d8b02042bb460385ca13541a445ad88b216a629e852e8b23049c103455d84323dc2251cf5b1eed124675c8ed2871b1644751417182e2396a15cc1af09223fb20d7c2b9071a3f6a024c1af00260e74251402b801e00340d680490aba00aa0efc7cb03be20ea26ec76703621ce438e8602857b06c43fa86c4850f2f9c394408f857a023a0f6c1ed050d080e0f68dd3040613746f544d98b5213621d6c3ad0b59233e822905290af410c82947a9a0864142398d02720690b067fb82c08e033f3c7f346ff9f9e3f92332cf7f1f2513b62768f66856b0ad47b3459d9db6167210bcedb042d186e7578ec48bdb3a1c74d42879ba60a1a135d0a504d5169e85290a88447088c72344ffa0b613fa248cfd7071b3f042d342b59e560ad210bceef042d0a36775828c840b06140c380610b0d05de10283f902ba17b42484097915a1b8c1c687b080d301a4612406f835e025c0374121836205dc0a081208c2f06bc30d8616839b07345f78c1689f72c9427d462d835e196c3d4457d95be2b8438086fe85a706cc16d844d05a5144e332873083b30764316436b835e0daa253cb2f168e2c8a24fc27d04e10e060de84a6820b06c408241c789c6071c24f83810a25130e20c81cd098615f232cc629036e215c51c8658837f06fc46748cd838e2dda465c1cd0af9231e4f78c28917306cc16948a7835e01ba188c1bd0621057e0dd815e845308a4612422b84563092163c1bf058d22760e68c1690c73f4c1ed8fd490c30334064815a90b7223431586b28b1307642c4484b946a28e461b4389846a08cc0be82e107120d42424c20b18e2083a423c8eb13e120f67c0837f1f0520ee3e981e7032606f40be48399d863a9c74f483585fa14ba40dc0cf04e5010e18a84310085103620684f3885610220b3c4f302ce12da40cc3e1144a30a2405c9b3135e0572404c9b108651f360d9831b0f991f164c587c48fbf2fbc59c8b208f9b))) (q (q (ReplayFast.packedGroup 6 0x235446b8216853b235c14e44f591ae1b5a10cce790e1a1d3c10c44c38e1a39e42ca41718e1a05c21c6c70d1cf215721c4c70d1cf20e321b9c70d1cf2164a158c70d1cf2165a077c70d1cf21cc2071c70d1cf20ac2057ce7901c63a1474d4005895a12bc25884bd000a08843fb87f518d20dca002c005184a04cc6028293015e14fc3f840af895a1294257847b041a130c07780af09dd0dce60281d596ae2ccc3b68b28815f08c43d881fd071102662a58545015e15142a5837901320dea057c351081e1ec404ccc5b05162122002c1d5000a189c0428c25180a04cc25684a5095e12c45ab89d509de2f4c3f8853f0dfa082410380990fa603bc14887b1036a0e22002c1d5180a1fc425784a514be191409984ad09622d5c37e800506e624c427a842503fa0d2401980ae89eb2eb460284a5095e2d5c357803f0692104c1f988e1155a25245384373895e129452f84ad0dfa0014651853f09622d5c4ea84ef09ea0d6c1ac837906fa250443e88fb184a1cfc4308801041a15541458291106a154c1b94221980a317a0eacc050eda1cdc3fa87f718d20752057c53f184a2004106828b052202bc17e858304421552057c52f0812155c2a980ae84431cfc11040af815e30d24a4cc050fea1fdc1fc894898df176463783508bb329a42ec86ae923329a448c4a5f86a210943228a5f06991bf6099853f08f5110e37e86e4820f041c17d81930886231a654c3ef0691329e389887c98df109452f4afd8862033c1ff40cd819a0bf249dc7b115f921863228033069210d4637402b806600aa2eec62b111a197c21a86b710b600fc49d40cd8066033401542a190c20ffa112ce7911aa1c3411285dd12560a82168c2d11561329609a8ab29943213c4884c918e3a26c2248c49110e129665d78c0e90b332441a3406382562162016c063005a023209dc8eb14b1048e09d81230aa924ae4958f6c8bdb39e474185ec993f3ab441c4c9d8b9603c40768c2b09aa0d3264dc0e901ae23ec64cc6110fb9325e1ad8350992700e41be80de991b00e42c34c8b949628fc1da4c898fda40fa483c173120d321e01e88b2990b0a140f64373862e0dec61a84df06e52a965718aa493df031c0b1828313dd320e74483bf1d222bea640ccdf115d31f629f820c800f0f2c00387dc98f70a3c4f84c7991f61f7400383ba950710c405d840292972a0c4a54c75886202ec2034c7382ba26f42b9412182560482638ce931d4e0e0a637c4250d6531ae40f8f7898d3249c496815c98cf02141034c6596662ae2123c501048e0dea52ccc2914b20ed2318c17b0c61099e100886d04cd318e09a81331561104621584110805307e0b9816b05f91ec62078c1e8db320041064683901e40b2138c27b04e10f566318b9680a715dc02983d4870f1f2c3d841f7985218ac63241af8e9e0e1c36c868303ee06bc7f842b98e9e0ae22cec74f0b3908963a782248abb1d3c2ae4c6598522ecc1f94c6399b22e7a529cbb1173d233e52980d50801219e81c8829207e233c36b886698c3141410f45398a72232a443cbb313522e6a349cf7b13d1176e60389bb172d139e32f888d110d0e0e1df8ebc868b14ec465424d8e9e40e42d08ebd1da209347af8f751f163e847d98fc71fba203c414903f119e168c2d284e709e217742f085f7205e40ec827876f0bb60d1434983830a3e12e41964c5f975a29c248dc0d701d2246a62ec2930fe7080413747d38fe6184439987d315b52d0e04a8b4298b708dc1188c3498b31f9c3f4815c98af2d5c2528b24973b2ec429e8b9c959f2b3c65686148cf30e5433c4c55807e03c41a684db098e2c82186cbb1175a0f4204cc20701320822162c2c5061a057222fc45f0e910bc617888b898a30b6c1a44c49925207565ab8b33165107460ea81d11869311e1a18ba0987f293c19084009877104c17281fc8b3f38fc2cf8e6d1cde075c7288598987308042f987b2986710742b44c1b862a306a25ec4bd1225289e2848fdc8bff289c2ff4c3196ae1a6c3ae87ba985b29fc5458402985700fc0f24c2785f6064c47d8a18983f106461a4c1b88261022597c735165d2b3e31386ed0d6928965d6861114862b3c3908a249833083462c820e97f3172435b433b96ae0cea5dbc26918c609ba0e5cbb7039526c65d78ab08ec329644d88a548eab24fc59045c39b9e077638681dc85830b042e145d78ec2175a0fcc1f91ce10aee1c38fd91fe10ae615d868303ee1b6415c4387870e1d523b2cff50ec90db62c0836c96cb02dc5b24b71802a2dc246dc8f511b52bfe05480a5127e2bfa0c2c70d0db20612395c32507261caa5f5ca6917f11b16614854f0d8926464938990809300340244327864e2faa15fc92d057d0e6e230839a856b0ad461441ed884207b260bc93f127a0572609ca8b08120ca222ec45d08be056a607c7e517313036069840097f318ac5fc4bfd8dd605725fcc8eb177e27ca159c9a917a60aca5f5c45d0d1d2f9e069860697cb2d5c0a14bcf89ae232a5c4c27f04ea30d25bbccf1172d2dce07b86b496e3181c347445788ae034c2024b6d885e10225b2c6110e462aca31cc71d05350afe2f582be8b9b17ac3a286390b9a0d22220c44103252d864d38901165d2bf61bd835082971c8c5588ab315fa0ccc0a54b5d8c3e0daa2d6cbbd113916a613e820a88af16a42d6845702b5) (ReplayFast.packedGroup 6 0x1060e98041034d15162a282370b19134640d87b109a1219e18a87b106f60d3a40dc3151275206614883448f0b14d41bd42b1856221ba1b5c08506d51d7e1c488b08883265c22044f58f521fb440c84f485572a641da412584f60aaa089c8eb175a0492086c10d02250b0e2f286cb0d9e0b0a3a7c92d06850e361c6883d12cd1cc638e8c688daf237453d46d5816a0bec31b86848da3288c15a46cd88360d22361c8e9157519165d98c0e8a93100c3408c3284a322dc12844b18d9a1b4418144af837a10d204ac09502f912b61a18736894b1744377857e86df23d42a442c385f60c1209cce5106dd001600281390585068e274868103ed04e6625865f180a26a462f84af095a12945c684b113aa326c09c84af095a129425889d516ae25043af4139963a30146128bad000a12b425284af09622d5c0b389d51352068c27587f50fee31a4436813883470014257865f096212b425289d5135230145d68b5709d61fd43fb8c1707fe0b3421888b5034517367b68f57107a26ca155c2ab103504e61ca882f128204e21b7c59b06dd165617d862707e913a62128a5d080504e61b082fd06b21cfc09c87b70f5e03ec10d8193084a06dc5404213853209ca0d1c54b0346109420040278c562462002c663004e001413d80d307de129425784eb16322c6c2e682b309d62c6460284ad0962147417e82530362049c1ac8c2516c2084c0ae857904190dae1a886c30699053631e89ab06d500166128005175a1b5c583899d163219141298201004e2f4c36a80cf01a603440638663095a12bc5ab89a916c213a40a685950e611b5e01384ea8dab2c6c3b887690e6a2e82322c027044113ae4d48c5e86df0f1436a829e850f3db47b08f75124507c63278192834729744d2854a826f035c35340278e9e191425288d507de009c06784af0cc613a406380d304a609ec36b85cd0402271400284ad09622d5c5e9894116c2219c64d843503462fdc5f78b0703e21f4c313812912822f4c34c87d305f632f453c856d06de19d443e8471026e04d43c284eb050e227a0f8c5e512fe07c2143c28711451b5e00284ad09622c6c36b89c517a610cc28e82fd184a049c2aa481591d60fca2aac8150aa923564d4802704a61d3c06780d301a2031c2748663095a12bc5ab8bd312822d8464d85950e62309236bc7e90c562eb425284af16161b5c4ce88610ff610d40944867984a1fa43f3862b17a625045b08c9b086a22fc094829304dd1cc621a820104f612b425284af09622d5c45f863d0e6229fc53347318c3e18f439886e9024e17940ad82fb10cd22fe100815d16a217ac4bf486785ee0eea3a7c645004e13a400284ad094a12bc2588b57163a2c64584874f175a26745e981a28e9f26a45848b1d004e13a40028bad04a608040a68201019e2eb433184ad094a12bc5ab8bd31936165421a874f0c3e309431e86e914ce17945458a7f18260bec60d8c3290c302dc07287231485068e129827b07f6271406984330a3a0bf461281270aaa205431580c70cc609ec12987fd0402068c4cb84350e6215fc1f788be902b084c1064645804e309413d8a34804f033c013421b928225ea0fec8e107e5053605b80e5043605345214027916a30943f28cdf0fee1fd42748bad0cc612942578b5713522f4c4a08433193610d43af8c690e9e19141f7851d03fa0d241a88027007e0ddc17e857f1002049c149820c8ebf26a43b687f70fea2eb45b083430bd6173440a842508261faa3a7cb5718d2305c38684250826152a36bcb0b13be076a22fc12708bd164e2f5815c8a9720bc4a087eb130112f660b847b94fe29521acc1270aa903e607c86b501ee095c3d9415f827e057a04cc2fb13e5001604c8005058712c40aac27b04d104a62bf803f12f102664d4847b01322ecc1618129096212bc25684a513aa026423d815485871d1c0d984af095a12943318bd30af22e6c5cf81db18b22c642e683ef06b105563158bb30cc612b425284af09622d5c3f88bd316322c6c5cd815518b217343a285c5084a104c4a082e282ab06cc48089090e8d02664d4800504a6080425284ad02662eb413d80c70cc611ec25784b116ae1fc45e98b1916362e6c2748c2504ee0a8c04c899707de326c21a85cd0a9629a436389770586189c2c9815c81332d5c002825304022f4c25284ad026611ec3f88b1b09d22eb45cd8c0302aa09ec0638663095e12c41518997193612f421a8731010a0b0c10380990d8e1b5a2c9c1930bca0c222a5c35103fa0ddc400858d0a8a152c2c947318e6229a44bb473190f61094386cc9708111b0e01f875e88f713a400284ad094a12c45ab86c303e62f4c28e839f08f61d1a361c0050d8607ca23dc1290aaa11ec39f8ca315b1165e3f387e9071d16560d887390b2e1d1a2c9c4bd09de164c2ca46c389d212b425284af09622d5c5e986c28daf12b42578b57057e05740d887390e8e0bdc56846c7935224044c84359836622e462c81db06b232744e946c382661bf4651887d15b61cfc482855511721d1a13bc277053209ba2ecc6c3086a1b1c5f2459795a2241445c4361806614641b0834c8b2b1ec41a8459389de0dea002c65f0009068e315890f0bb2068a002c0050fca08864d48220800b26a4002455d91ae219a126c8d711aa09320d7c8d51cf21c340d742b991aa1c3473c82b8842f)) (q (ReplayFast.packedGroup 6 0x21bc2df82870dfe256c7dc8fcb1fc2208c156855d09ea203c7ee8fc71f663ed47d4838d11c60b2c042809881e323dc6dd84d30b3e25440788e891d222f4c04b8fbf1d920a7c63c85a1070610cc7688c0310e23fa461283bf1d12142471f8223017a17b44ac84d30b3e254474b85b50b6e3d5c2768e91193e3b54283881f16ae20f43328f5f0d26253c2df86ff062a07846128dcf20fe394482a8bad1d3e05344f3841d08263ea47db8c4a82cb1b1c5e982bf18bd03c65e98097150a2d5c5d98887173e309464d8c0317ee320438c831501e22ecc04b8bd3110e2e7c3f48a5e81e305945ab83150cc603c20a6c363047e0ddc7b685cd13d6256c1c68fb91f6a147a078c7e70fd218ac3fe88030d6e04a426d84d5164603c451c409796ae025c47b880704f629a45e98c2518f21c44161814d057e09ec069821f14d21a1431e8b5d0c3e2e140ec421f8a462e4c65b8b3703621d1c17e8bd3057e148c5c98cb7166e1ce45688b8114d22ccc47588d318c60c8417b851b040e02140ecc91f01310536329826904021dcc0b4816d132e2a4429182fd086a17945c0840503260bec3f583c10c6e189c2b683c31975025e7648e3f044602f42f689591b76134c2cf89511d2e16d42db8f5709da3efc2848b5720aa025c5e98b57195630944578c790af20c543ce8bef17ee1c6452f81650af21e7452f8bef17ee2e4c13d8a9316ae2504068866317a630944578c79029a06cc375880505f609bc2f28cae829b2d5c4a080d301a2198c5e98c25115e31e438c8cab19460c542bc862b1766057445f85eb04de2a440b48805115a0bf4656887d15b60bdc290822706ea2a2c4fc8c33029905963298cb30345025e744827b1d22327c76a8507103e309445783bf053e16841c1883d1da219944388f5f0d26253c2df86ff012e2d5c61288af062a2f4c63c827b0ee61da413782690402198c5d6894102ca2a4465185e50a961f4c34c841d036e2a2c4f384090a02147448a4097843e2d5c61288af17a6300c44d8a7f0cc228ec126866108ee29fc5ab8bd303b2297418a8c7907e2279c1aa894116562cc43e9837f192e00fc21a85e510fa159c04b8ae1134109363298201132e2fc210fcfe919463ea47db8fcb1fc2208c1568367107a3d5c5e98fbf1d92142482a86631d3e09347b68473043d0d9e134816902da0bf428183671eda32d265dc239041532de31e8b5c813323ac4a08098900f29a43638bd3176618ac2d58c790af20afc4c08685166e31641618bf70e720a6c38a89c70e32064c17d86b30c6e201c2b64cb59d3e09323e8c7d107b932ce2bc8a9311c2123445f4caf84022a42656cadf0cea0a0453283f494bf2c5c5b081da8f3b2d5c61288af17a632ac2bc831518f22ecc5d087e714be2d5c5e9857918f21dcc0ed890115a21ccc3cf879d1522198c0aa4a5f94762c7c52f8bd30cc632b437686ef0fa532b618a862b0ffa04a252fc653034608040018997091a10d445f41a38346297c64e4cab9766300c5d087e90fce12f25f8c64b0d3113d681c902907c613d2161c2bf0cc6196c3298685166e080439c8309058621f259bcc690dae057236ac8c313451a163b48c690dae076a1c5c31507150b0e3db8333058511de07286d487130a94329436f87120efc2d2416594fe198436a86850c9618f434c8193097a305c5ec8bc906de2fc40ed815d113617ac0b286e308d61ae2239ca870be6240c39c873318f210d450c843b166e230c456879d163e2284591847308ee0a0228fcfcb1f8e147a651c315072a104c60d8c9d86b6279a342ca7f0d0a0dd450f8434992f1ccc53f8c790d3210d42f2864b0f3a1e5444d84db06fe0d2401f856698fb0e5460d4c658bd61eba62fcc59110d1c46601892914fe1c42625c9411f5207846e78e5112f60b2c74f8219044a3e2c6254c578bca1b82625c95b1f663f342f7851f9fc23f74411851e8e331bc421a86f30e661c6443e4aaf83122aba25eca5d0cc212f2155ca970555304e26d8c56981f24f45b04be597921cf259bc93307f218e62468a7c829b18ac0a6863901622cda31cc1db0c722f9259bcb3716c118e639c863897cb076c246815d0bd62cdc4458c2b09b60d5259bc321182e1022585c59f12a1297e20e841303ed101e20984068b572fbc59b88990b55296e39782a8948710d424686b493db24a460182b68d0704d455b40cb8d060a72015c0cb0055191660286449247296c43748d39666222a3e6c7cd0e8d0a7e6dd8e3f1b9e078414f42438c96064a120c8d308e108f618a823d0486248c11fceb31d6a090411f850093bf20a481f49dd9eae3db441e89d893a72bac35c49b3886a0dd21c1cc2507052646231846112b926060ed85229033106440c46fd8896126c37e46cd826631f2046c03b0d990116022808c86ab0d541a4497f83b62c924bcc1690b0525de1bb878e8633034c18c496783be39924aec74704d10d561aa834689931324308436198122c7a18cc31906c1252610a820e893f02e424f431186ee0c420e8c40f08321ec40e8828b035524ee3a3812713d924c61e28e9292471ec44f34919955a2aa41f9451f855a203c2ae44b98972147c4ae49099ec23dd247ac61f11bb179423c48d79f16256c7d94815975a205246ac8eb18c922de26b8c34914709ec4ee489f9f8e20420e9ced110e100e601c837d0699) (ReplayFast.packedGroup 6 0x13dc27a816d02d21d1c17e88350ca6101429a87b10a0f0a6461244fd91c232cc2ec8b5087073fa42838b17070613f227ac27b09e90e0e83f84f90ee21dcc18a8493090638fc1118e511cb2138c27b8509107a3d5c7648ac1015e20dc6dd84d30b322afc74b85b509220e0c5e98b6118bd0e0e744827b06b23a445db82691d5a20e414f87471f7e29342d0868f103e0e0c1c983ef0cca074c6128e9f1f52279c7af823d0b4625941b1869311621bfc56184a313ba3f2c5188fb50bde17847f08fdd0bee208c407902f058220a414e45078fe213f63b983150926120c13d835904d21d1c27644f586b22572276c39f0d1d08be1178c0289cb02a40588b2e89bb16743be44ad8b3a13b2248c5b709d911de4b185a683f307e44ac44739dae141a083c1071851113660284ac83df07bc62a4379980a311a1b7ccd90b2d0dae62c8714867320546144113822630a218cc0eb12350bbe0728b64859300445b842c7854630e204cc89901310b1622c88c88587135c40c4027804e30a2155c8c312950a2e226872a84a30b0c612424d98e230920fac1f50589032e7f08fb310463f1c3f68fdd019508be1288039090608bc27b84e3091e124c609831504f620646128287049a05a417e88350d1e14d43a3890b1035093613d826906b209343a3428782da0c62128c7730072120c1178493062a09ec1ac82690e8e034c126c3fb16e108be5e98c03101100ae0b6802a83a3160c341874883930dbc43741c5901e17bc7ee4097872a105c2024039812e00e460241c190fa0b242384039807222f404b41b985de22e201cc03917a6025c1bc406f80f601ba0d3ca6d167104a643e8adb17c2089a077c0ef10dd03fe115822f0e7e3182073c891111219d204cca6d0b5900e604c80390372070404b80e700761db46048c130fdd039e20d831513ce0d6c06384028073025c01c8b570eda2c7c6048b2309b6093404c81c101ce00e45b08097062a2d5c3b68b1f181213743a5847281cf197c26d8315184a21dc4348125025100e604b865f01ce03fc1908039012e301201cc413081e106420e8b571282026427284fd038a06e40e481c1012e1db46098039034e0ce46128c5b045e08b42a9881b03a20a2c163812d00ba05f40de8bad0a2e1fac105870706d5039e19089e701fe0d6c0738099037211da07cc4cf009608b2073cb571282026427e81b90382025c3b68c09147e24f449f889b148e304c5958b31034e00fc12880f90556039c612425197b2094207fc321012e124404b876d16ae30245288a3f01fe2a9c209803f050d124632f8473812e02640dc8b5708e6279c1ad8477880610241cf893a88e7107420980fe81f30bec14088890e061ac204cc09716ae1db407c8c05013103e604b80f917a60de66028432869b31bc1a643619d7a1242161ce9f18e1086e5568aa90d5503fe553885b01fe086a126c3150499039e6098819062a00e42098541050e279c01f80e706f20ddc62d814d052631b456986ae85570fd4155861f194d096e1a184ea81f3025c32f8097184a0b0c239825b02da05a417e82650eda2d5c18a843116b626fc281841318122bfc1b08c13127a00e43b688b501f2250423b40f991ea03e212dc8b502da05a417e826504b613d445a876d16ae302452e8a7f18260c54327864b0a2513d62818a8b0c96193c3b68b57062a328c4df851309b61354609886909e9144e01c894108ee064c0de814c88e70b0c0b6816905fa025c132851f012e2d5c39d8c0917e62ffc2028ca3083a216c1e2871884372efc10d42c3984a025c3b68b570a3a21b4432887f18260c5428f827b0586152c04b876d0a3a21fc6098b5710da309428f827b05860c5401c886514ba29fc23985130c9600fc1438941082611da2a5cca3025300e44a08aa305f611dc65c841d0252279c376843506fe18442b8451f812e1db443f831518262d5c58f87e30fc2305c6518941078a177228ec097044113d64a08aa305f618542a583f50c222ec40428471098704d4103447785f60fd44bd80850c4e2ec45a78193037a2002239cb57116a302453f84bd0c9e192c39c861110f90f165df882e86cf130c43842c3819e150a04bc09702c609ec0e4826e850f2d5c58f8c1306420d22126c39508261c320c2cfb5060105967df8fca829b10b42a08812817b199c335815c812f30944578b57029a025c6128283018e09a43b98523180605b40b48bd31f7e39447648e3f044602f44ac85ed1b9e170c63c81850b32254474b85b50b6e05945ab814d012e0a0c06382690ee6148c601816d02d208fe17e821f883610120b2d07f02ca3a241df8e910ca6327c1008ed5132e141c3be82b316fe3a7c6418ed110e2209c7f4850920aa234c24583211eda1e0c7bc8fa90b7227a44b2894f0dfe3edc7e58fe110460ab42ae880f1fba3f1c7d9895b050e21bc2d285a3078a0b2c53487ea83b3105c1678404829b025c20d80c705062d5c13487730132300c18a80f1993a100a04cc3151476023204bc09701e223dc7648e3f044602f42f689591b76134c2cf89511d2e16d42db81651d123a4464f8ed50a0e1df413d8a691f7e39445ab8dcf053e30940f087110b420e0c1df8fe91da221c441382c3029a29a45e986850c3e32dc48f843316fe02620a6ce8920fe142482a8bad09163db474f8f790b4616e44f485a5129e))))) (q (q (q (ReplayFast.packedGroup 6 0x9440e945fd8fca29d200ec4c70036007464645ed851e20c22eec7251361176e5d789bb14e117661478801016604b43a6449b824e08f410643ff8ee62dea0afc73f099d016e24d817d1002057a023c04700b60ffa128c4d30b5e396452082508b9b17545a2878c853f29a414f40ef9d3e03ba2e1ca870c6e286a2dfc63303f516de28080de8b5b300c4dd843c8b4f1f940ff45a594c226ec38845a197a6176a2cfc4c713b5010e00d801d003e010a2ceca8b0862193a2ccc907098e12da2cbca690baa1ab22c1c2ed166d11ee4d2847a8ae310bc2ab85888acb316c61242a185fa0a822aec8e915491546215840a8a970d0c5cc424b966a092a2a2c9650dfd08f61bb837d0479092e3908ae508e108f6125823c8a7b24143a9413b934a2ed4510813a8a3f2ecc34b451d8c222adc4ce860c81672004059817c822b2d1438d830e821f043c08a817c849f19ec53f87270ec108ee11d837a8497093c125817c8a370fdc25b44e19002138228bc37f1555144e2e4857e89fb10bc20140b380fa02ca264cadf15c213220a3cc250ab2051c26744e1984a156427044fb9d222bec0e94167898e059a150c431054113e6545869889db240456d44e7847206fa239cebd08e5138e2e986ef0d61134637a80e0892701540be448f91d6257a23bc4770fd5120e551819288ff31a423f4481864a13b223bc8e50d55117e246891e87df29a40fb426b88ee09aa1e5ca1519ca284a1e4c29f0c210f162338465078500c6002803086cf3a7c1b343c38e8e07ca1e0c6290da10e0e7ee876486e71d1c35e4363967a2b7c55c40bb81762d6a1aac8b518c90d367ef876485930f2c0c9429f8c4e288c4f9429d82d6117a143c79b02f909363a3885c848f187c1f94231928229fc43e8aa30c9e1842065c7c70f9230da01cc03907e900c601880cb027900e65d88c668063032c599803116ae00e406382830e5a0a74576841b187d00e661280390062032c5998b570462009c5f58247072a2efc53488eb0642093429e83c11536233c3918286849b2ccc34f844b0af21cc44d842478ab209ec3fc824d132108c6534855911d62ccc5ab827b053e09ec647824701a603443038ad70461091e190827b11d62ccc329826902d22bb461f8bad0592318c4028247010a0f0c19c429f849a26441348a37175a1fe43a383f30366187c0ed8b22853b09341344287938e0bea126c7731645091e4a488a6846303445768747130e22e2117c31516b508a60ee8598819700c40658c0482cb058c51740318062059445e403196ae00c40b2882d0ee6148a0b2c03102ca00e43b6803b08360d5426d84fa82cb00c420d882d018e0c544f3816902da0d6c17e840a806300e401888bd16ae29a415b8523124e076c30f8339072a1dcc13d854113221a7c612403196ae032c01c876d1476138c27b8c250ab20b0c118803108c2120428d846304520594143822f169d00c601c8b5701961db451d831509da309427b84e3058608c42ac828704f62b5c41a815b0e8e059429a881b05320fb413982eb0062024c12642378f8a091a118c2370462206a0b2c8b50eda0c5432f888d0c5617f4273834d0fc21d1c143835b097a0592126caaf041d04960b1812483c7398c0f18e64848f1c142b242459446285a11ec247048a0dea117c0310c0d068e07280b50fd506164b38e62829f398c0a78e6482cb0bf428140f18e461542065c513007208bc82a907f062a3fa427184f709f2142461280cb1c7e088c560803909f2394472c822f20aa0e0c2898bd3184a22bc6e781dd0b322afc74b907f1eae3b2444387e70fd23a7c3a08a4d103e09343298b57034623a427e40cb84f6032c7ab8ec91c7e088c56080af09f2394472c88af1b9e07742cc8abf1d2e16d4248883d1d123a447568839149a207c33284e309ee08f418a848f0926120c06380d1053e168475e81d31ebe1a4c56480f104be201434783ef13ce0df41bb8801045903c613d831509c613dc41e827706b21d1c3478fbf07260fbc37f8fa913ce2b0c1b18fcb1eda3f847ba882314620b047d98fc71fba203c414829d205a40a426a83c48197194c134829901e23efc7ab8ec91c7e088c5608e511cb222bc6e781dd0b322afc74b8e891d223ab441c8a4d103e09ec11e85091b760a7c0f085a11d7a074c7af8693030a3d5c71f8223158202bc72c81dd0b322afc74b85b5092220f47448e911d5a20e4526881f0cca2b2437f823d1fd2135462784d7030e062c81488671cc62d3411b8373041e083445883c909463ea45188ac302ca032a0c2c3c51f7e14247ab8223158202bc7288e5903ba166455f8e970b6a124441e8e911d5a20e4526881f0cca168475e81d31ebe1a4c56486ff17a63fa48148b4d1d3e168c45884a314622b140b28fe110461fb414e902d101e3f740c289dd044a2a1c34482cb0d310f162a284d081e3106c07841a3862a068a126cf571d9238fc1118ac1015e13e47288e59115e373c0ee8599157e3a5c2da8491107a199427184f7047a3fa42498483018e0a7c0f0824d03a63d7c3498ac9078a05a41ac43c5818e36ec18a84f91ca2142441e8ec91c7e1d1c3478fbf07260fbc37f8fa913ce2b0c1bb83631f963db47f08f75104628c41608fb31f8e3f744078829053a40bc2fb83c50bc227ac3af89dc8a2708bc01c8483062a13b4247849309c6) (q (ReplayFast.packedGroup 6 0x33c33e88b5167e03440698b5712821db45a98059019e2d4c33e88b5167e03445ab81b10e721d1c014823110fa0004308859d0c9e102453c80e70e11016602c80a50c7a02b443283cf07ee018c23a83a4815b02b4052867d089901660678b5317be19f445a8b3f01a2034c5ab894104ba01645ab88b5167e1db41fb8b1f182e11b41908941116a21942928bd31936064c384840c80b32f4c61288451522064c21a85eb0c9e0f3c19b815d14f221945cf81b312022ec45d3874715b62b4402c86750f2e11ba23ac6f314f21b921d2c88901ce0e92031c8fb032610d4031822a88df139c106446d96ae25042758bd31852211463e859d032510362ce8408874f2ae46638ab4874b1c3459243518e4a1e32103c2df0d3d04c626d8348811f22d459f4063940e2804372405786ee0df4409405381a2097433e805701a6031c3f580630a5a301445e89a91852271418a841316da103417281ed17a6301402989a91852104c18a89c50fca30942a7846f08ea30ec5eb86d880a72e74029873b05ca023c172823d06a2132c2b2408f841a11b40988a8080c714b409e8315180a205c0318413010f2da46144063902e301430c8825176210f4612886500c6301440b8619104a021c4128c2517622da4614846f17ae0ee2031cb6918520b9403180850d5e00fc478834906ee0df423686d880c730a42bb8063059d021e5d88c25102e00040ad8059040e014410682330a021fbc4f183a5010e023c1d347ef98520b9423783508fd7015c069852d180a205c3f1c5a10fea1fdc60b89748e632d1c56d405780ae0c52388c60918490b7625f89d480af30745ef82dd04ca19f412e80d3018e30a420980570e62021403182cf0e211cc62a788d118463094478837706fa200439888128fc30e7c42142dd8eda034c37686ef183a30a413287e10e8e0b3c16e828b05ee2f4c37686ef19311f8649b8bd30e7e30944648145116a2d5c22047c9897e001425b47c781ee15fa257c4af02f91f1633e8c09134a1f122a5c9a9180a152a3e2ca5d14fe042c52a479d8c56298a36bc45b0dad0d3e263831719250c8e3088ab285530b7c1a7417382e60c8c154477d85ce2c022cbc90f112e18ac66085968ecb17943e082f88ae30a9c27785708ec326a45378c288a1b2a1c4818985141e143431e891d171d1d7e49e8b2689fb0c5427e475396aa0fe459142898512232a3a5c863036a0aaa36bc4c70dad1cde4de86288daf0c5c4ea46d1975e3052363c31d0b3119fe3928b35107518ee100822c8bc720140ff417982f21af20f2c5e303c918d635e8c248c3b260c0f2837f0d8d18665e9882519b22e5a1d8c3b11fbd16fe3ae8b7a8b5729a45dd8b4111222272101c28f0405147613e89f080ff153c03f450598660b9c1a444bd985202d407282fb135215aa240c66114fe0dd223bc15d0bd618d2053c0a7153d0ee65e386d083f307e47318ac1044638fc63f8e64874b30a44d683a4876f0ee41db42eb985229a423b40ff85d603fa128c9a50979038e071825083a7038c0e943ff82de0ffa230c65f0c75059e18b816687830f0461443ef87de30a20d1c0e9034511564d386d68627118c3a442d386260b4a09dc13b1851048622a8120809b0cac02642d5975616aa157c46109010aae1578fd2803f007c00d87a083f72cec3ae8b2282170b5449481fb0a0a293c1fd8a4b07e20c8413d82ab1496293c28e80cf148e19fc0d88169182e0d6439f8bd302150aae3a382d9104a279c0dc8c2517620df45e3881282172d5c5cb8b9f05562b640858ba70afa0dd228ec3fb064214743a38ad718491646308819311f61f72282cc2903f6293c52587f085ab07ec525893f127a31645e98b76845718642df41fb83f608ac61241fb87f628fc525832103f6305c0d887470d821a3c17b82d5171a18ca16aca4b03f6305c0d88747147e0fec360832105ee1a3c60b8a4f14961cdc2828632845702143a585910e960b9c0678a470cfe06c43a382db05aa0b646148bad191608ac2828559143e2d5c319894113fa26ca2c8cc170c3a187c614827b05b215042c887468457189c5e9893d127e291c52589c905561b4c1688ab31662184426481b50c960dd440082010c8608aa3a5c3f10e96305c0d8874707f60c8417b868f17a618ca3a5c0850c3e2f5239bc52f176229c20fdc63d07f6292c33f81fb171a03445238a3f06421cdc3a388050e9628dc612474b96ae033c33f8a3f148e292c0fd80d106420fec5c68737100a1d2c37786ed0c221d1c56c873f06b11d2e35986e5052621943f9473793161b0617382d918522eb41f945558d8230a212cc25904be1552398c13104191cae0dd88628e2b2ed45dd8c368a3b0b6434744c3966a14721dbc2e7076e130c558471198520b941e6470d97ca2b6a0f8c633108a2d5c1848a01132e17940f8470780f6081a382c7ff0ff62342157cfd507ce0aba381cf6d07191b4613d8c9310251b1e01f834a8d8b30a417286c48d830b642bb420986522bf203fc07f04111ab626380de8d3f0ddc1a78347064223f234bc41718e9109e3f2842718490bd63928baf156d0b4e17a82d28d27301439b46858a0208f4341c07f1411041638d810486e32a2c3a98c5306e119ae599877e8ccf29042988b0a8c672d5c360453d942a14f4509462991be29ea306c5091f550bc616a82f083a7) (ReplayFast.packedGroup 6 0x3db441e85ba870322d46008bd916c6268a102c2050341029621180a486f317942b3434198520ce45d6834086e3106c18a8a8286d3058c2ba43418efa0fca192c03b098e106c18e807285bb1be42b642d7924e18a2158ca230b850a862128404804b04b4012820c827304e42d142658642136c254877e84c71db46048c4884bb240463942318e560aaa116c28509ae14e2115c5b90cca24ac7bc421791ce2b8c1d34209981225d2103c209073e0a820f7c08104162ba452941eb938a26ec10441b997a62af20d4c299054e30d20d3c56b056a1df20a8cc29134a0ed20a6c31705b90506391834110aa214439e8ab6827f24a4335400b9666002a09bce631cca1f3c3ea8c3682173a241df82b081cf02d40734037806e2002076cbf50b55039e05b813681572ec44888576814f0b9c6524087966a184a031cbad11a901863178a2480bf0c8418b8b1e80a7239c25988bb026a213a020c0c70215001e47d800702a20e02005c03b09b611b2000c0cf0cfa098c0008087001604fc61280a6804b017c03081a8801702ac0058c25010e000407380ed004a05043a3831b137626a45e984130e520b6460d83d3120a2a2c1ed85b30c6e18441e740258002002c6128265004a049c3044025810e033c07380ab00022f7c61281b90cfa30140128bd3174203b45a980d10016099412e87470366261c020887303d6018c0d3404180a62f4c5d08b530d26217c44781a7120a23ec17b819315220b5c327859d0bea05341b88369182601020d3cbd3034e0e9430841a795b62d1c43581a680a72f4c543894512060f92012c00117be02ac0dc8541184a03b460280c70016021c029867d04ba21945c281410e8e0c545e98b5303660de401282d917820bdc21a86f10de60eec5718a2b02a611ba0dcc0ed015600045ef8bd3180a2d4c063800b184a19f412e8b9f087a2ec45d18ba710ca0c540a0874703660d0c01282d917820bdc37684c90e621ae2012c5cb0b92009402b82d903dd03b6055800101a6002c6128141059d039e067867d01ce21b459f40e7819e30145e9867d0156035c5ba822d180a02ac5e9867d184a031c06780e7036a097410380ed010a08ac10380ed010a30140da80d7019e031c055800b184a021c00082650cfa097410b84e3138e217c2428b9515221d1c18a85df0371085e10380ed010a2f4c602867d184a02ac06380cf01ce06d412e8413042e02ac4dd86ef018e034c000867d111a1ac42e2833703621d1c1ab4217972a2f2c10b8bd4845729c42fe8bb1172a204c209822a845b16b41188c1a84570b7c5ea421785be204a103c00b015619f406380cf01ce30145ef8bd316ea06d406b80cf018e3094043800104ca19f412e8bcb040e217c2428a910e8e177c21683250371081e21286ef036a085c07b865110e610940da85d30d42308c0a68167040d085e35b8bc1010a2e541e880831025039e06b80e7044102ae61480ab0cfa031c06786ef042e217c59f42178afe03dc0f8c8b50ca103b606b80870cfa031c06789cb10be1bbc5b98a908157033c614808705f6000433e80c70f8a02ac6148bad185220bc4d440ab832622d461486270b3a0c545d680ab185226b42b588e1180a13ac12d886501d902ae2048c331351002e043800100a640a433e825d07f6034c06880c7019e002c33e80cf184a00041318087027e029e1328a370459002e2658b57116a2cfc431876d125e2a440c984351eda17ac327859d0c6e29e4544800b116a16740db85eb16ae39440fc80af1b76134c2d78dcf03c205c43338e970b6a3a7c09c8e931d4e1d043b6821716662f4c11581f1015602c43fa80a706f108ae60283371652249c1158c68842f0f8c81c8fe9184a3d5c41e8413062a31f47df907f180a2f7c5b48e891f56085c1fe9054801730a417d8627062a002c1768a0303e1002e1fa84250812133c0458b57116a1db405881b10e720bf43db887d0a960e1454b800a899f2eb42b582e711c205742a58617073e21fc4328c4d09b6304c2cc8b2484570d0c115422d81a60cbc3a3413f916a2cfc6128c2913522eb417d882f0d5624bc548819311c217d42f581b70b3a022c18a85810a9608e42808559027e08b21fdc0870cfa0fec06788b514fe2cfc327819309972f4c42243fd885a131c00e897702f90fee1328001184a28dc06383fb07fa1d1c3e2868f05b230a2244cb4318491216093871088df1cf455c40ed886a2a44076857e810f021c612446d90b219021aac73306a90bc62a68bce810f033c069883300a6000413282630cfa2b5c3a382f1065e3014043432f859e2bca178c1b315ae301418a8c3d05fa0e6c15782f118520b9c4d4832f0d56136c59a8b3109d621b443c834308da183c270446d8bd6050c32886f115ed0d5e18a8413059e0b643948c1b06ae279a206c41302c325dc1dc4141828205820dcc1b317a60d0c12d87e118522f2c40982d703710fb60ae87270e6d0f3e50387dc834f1eb432840e78dde02dc43688650f8e2a42005c0e70cea185400581a6874b193c154ca8b14fe31f2118c8b516ae2cfc2ce8941032502b61bb82a8814b30a404085410aa90166634866a80971fd42d0400184c61db45ab80010912121406980d11056181c6028b050a4e2c7c5b484db064230a42098c93184a0fb411684cf00962004280878e80531fdc2d64001980a))) (q (ReplayFast.packedGroup 6 0x15e415f864f124e31a4386c1db15251b665d78b33057e27341b5460d90221834049464f87de234c3b48336885b1f6c72843c18af224041b542d582c61dcc16a8c29085a0e443158a690ba6179433182b5066a194c449820115ee1b621c8c3c107210fbe16b81db152605721c8cc2907de18ac53488e50e19054e0a983910775183e658864e8a731d6c0ae442d985229a425142b792420ada10bc8eb177e29a43158b3308aa085c55889730e3a290c2e985cb085a23ba262c16915d910567538a56850b30d42628415050a14e2299c5330c1d1cee3bb892d16411cde1808b828cdf2bf433785428c6309ec00086308e631ef439087590b99150e13d80010a851cae5ec8c36840f0ca4103472985d630a230dcb3b0c351c7e21a8aef0e3d1c8e32f888f09490b6e16d84530f911c7e4e984348e230b3c209840a879b30a417283cc8a1b1fdc4e18b96880f0cdc286427f859e101a0f6c27f03d91c3648f8192895f0144012803d095e21ea380c1bd10251be64d4882486f31bbc3e083788dbb23e405746d983ba1eca362c527117a1dcc12443cd88260f32361c0cf08621a0235bc63706e90c1e36783070919081e0bf8181040d1ac615f85828613265c18482ed139d07ee63481fa845f033c11741399b7604e2032c06508691abe34d8378844b36ec6e78224891322bc29e4095984a0a940108023091231dc04a46a198061f8a225c27b08961e1c34fcad715d91a5e2a7840c8a7b36ec29e46938bea11e22cac595032504e66e781e102711a3e44a8280870f1ccc1c342eb85f60baa112c1e104491a0e8178bdc8cfb1cfc1008820879b30a41cb83cc8ce3301421e446d88da1d02333c1db0a4d1276217849c8ccb09941a341af857606bc322c01f055518664dd8c030c3119064b5826a8c5f0b9c00545bf966a16fa1efd0550edd0f665d98c5903710c4618881d787b20f7c61a417183ae05c2314c96b159517fe81685fe835f1dec7ef81ae85773f7415d45ff8fda41022dacfcb0e0102be05785b48b6316c42da43ada0fe0eb212ec25d02b913860068a5a83bb287427040c180260302075c0eb03b90ce619c8c28865f0044197414d8892053222cc16908b10b762ff82dc8c372d544f2461796be22820b8c1711481185616c800a8b0313542c04407862a101a120cbbf133a1844120423b84761402309c62518990f3e5a38b2b079d183e2a9852e8c132f4c44345fd800221722efc3e51f65162674f8589184906fe3eb86f110a206fa2e1c2a309ad16ee3f28c070bb516e67d58af88b6728c44be44a3985226a425145af962216622bacf5f0ae9162649885888b5b24c454643e187c21e820cbc1970d5915d647f85748b57131c18e8b01189908be1ca8413045d168e6128e9f077e248a2ccc83d15f113ee1df84fa8b133a9c54a40938126203a2c0c2e506a5147e3b289ce8947147c61444779ebe11da1d8cf610945024e04983b0812b309404a88a4867329a419c40c181821e0a2bbc2350d050cf6728833c8aeb2be44c4892b1ee9091e61489b7048d158e22884b68abf30a440583f48aaf154c2ab837a8aab064c30886c289a72714412436989a622046e78dbb051e0da229ecdcf0a79152e19b88248a7b07842cd44f1866e1862273c32112521022122c6370489138e0e489d889c328840658b4889af000413944cf90961a6a256c4610e8110a62ac8428867b134c72c8abf067a38fc11444a9815e11842b14061936e01820b8c4d302e108ae413822a8923207c1154477903e3dea0fcc1f91d2911b60fc8e9688c32b0474b40af958202ba0eec0e503b9093e603824e865f005c19743678ce211da071c0e306cd0f2e1e5853c86b324a425440bb862a02ea0b5c16b06b102ae5d680aa88b3116449b40c993761d82037c0c900dd02a6054846c845b10841164455924e1152111c925137218a20eec69b0e3e1e32092cc0514b102e605c81250b4a3d5a05cc0c70172373c0ee8491044612b404b8c2908361f6423042238b5e2b043f284cf1d922b34526822313de0cf2256c491095a132405c8dcf03ba16bc26b8c29072e0e4c40286d1180a20da26bcac10c8a3b242678837159a058c526833d04451326063821e895b031c20d89c50809124605c8dcf03ba16bc5608b0b09922f7c7648acd149a088a230c283018e10143968aec81732f7c61280b9054a0c2a111ce970e8104960928e3f04462b042678491095a11847648bde88c33a2474a8740824b11840fc8ac10b5e39440ee81251b9d118605784d71d12133c2488ec9180a118226bce950b6a12b43a044d383ba16ba230c7e508c1133e74f8c25015e0efc30d44cb8c861bd424044c9815e3a5c2da43db98520e541ed42b796aa0ada220c185039101be1cb806e86130c2439c87b701f6110215ec739057912ce20d831d080512a61908696812717bc513407580ea024c1cb88a6893b157c2c444858046006c13e880100fa21220dfc895037d11be4d386dc88db02c419b8a7a850f0b7c263828687633eac2f783b083e317ac0f8442d85da0a7a214c54107f7116c29743e5946229cc49584f08177106c05d429788520a5c5e740a5814a30a21edcc2908461b1207bc3a701ee1b9a1e7cadf11990f36614807b07990d8e5d6836283cb17140f2435988ce0d621dac08109390e9e4da86b4874b1bc4449879c870b) (q (ReplayFast.packedGroup 6 0x29945368a691eae02bc5e989a918f210d436d857916ae040410b8b3f0ca20bec2f58bfc815f36ec440884108c207846e78705015e293426e84910a8a20f481c8b57205225041f18b4d086a1ea40948f6d18d62be44b8882319121de4028904b132a20447e388d7135e0a9210bc8ad031219d406880d310fa1f7440b873f120a116417e87cc82f330a44d4817882cb30a45ab862b086a0b8c35983a70bca2cfc14985c504ae08040c4816504de03443b988050f6a06cc389417998522ecc2bc8b570c56250408081fd12f605742e28a428253240c2f98a870f121b9c10088c3115a19d4094416389aa05940b182c5033e0dcc18d8c5082bf26b417682a10e720cd43c087b6828f1b2c1824047828e19843318c290ab22d5c4d48bb317a6085c3ae855b091a0c540d989010776054c1838a230d3612c43d98c31054605e4113815f008e2a2c1814217985226a40a386631d9238fc45786531b9e0a8c728844b03a508460c4865305461eca0e9cdbb1102210423081e10e0a02bc52684dd18522ecc5e981531f7e19847f485091f5240a410b83e302023d5c24684910dd617ec41e854514463db45a6814f18d6074c57c8e9f135e25c40e488d7104627747e38bd10bc220442fb85ff0bf20f7a0a3c211028d08562fb86830ef1084661481231352112c5e9824b166a0bec17a8ac70775074636c860f029d066e3998adc828f112c36d8147151629e40cd852504f61a7a0cdcc29062a06e45d989a90c56140c20480d101a6109461986070a160e9451082af03361cf43a3880503a1051e8148c2903723fa47d48fbf0a1238fc4578dcf1b760784440884108c21c140578ec9149a137410b8f57092215145a683e30af226a45d98bd302a620f408081471eda31ac57c897110462f4434a814f0fb639440e989af11ae3f1c40885ff0ef2014482585f90bee17844ee81c91d3d051e5e989a90db62d5c4818a8707f217ec2728a190606222c1b28a1d1442190c39e81e5028e22b4426869883732ecc2bc8c0303721f9c12841d195be07420e6cdbb085a07220cdcbaf186e1cf444c81cc833326347644189840222d43294147984a0a8c0a34145951230da091c897094903e640885e10f52277c2fb82e080f70c54612865301a21d1c40281450e92048c13780f9033606642db407587360c542ac854104f61fe44c88463100a1d1c287807500f6194c10a8211031604b40c485b682ef08b41cd8413072a309424e83150ab2080432980d101a61d1c4028607028a1d2413785330c7603e40cd819904760d2a032c7db0bf62d7c54385f30eba125c4b482b10d360b1c3da82490ca6089c0b686630c5a05dc032837489d317941ee856689b315643fc8aa1023e2f9a25ccfab11ad10862d985050e6e208c64487790e623f1c5a687a909b22b2c25c904b0c1a26521efc77920960142178c4d9209612e413542e18ede0f7c26c8acb09720cb20a9cc29143e054c355405189b212e4565403da09613fa012c4d50a7e04cc012803d00a20b840be421998520394074859d09d21652077c0e501d216742ca841d0811038e07180ef1ec20862148c42105220bc224ec4f7054e1272060c00d01810eb682783ac87bf413c1ef44ffa09e13fa3bdd04d07591de682683de8edf40bc81d45f9a05a17e23b3cf6111fd12e682a84b88ec341543bc44d9a0aa13622dacb590b691cc64a385b48e3b25942da46ff96b21bfa2e0cb590b811c5e4a385c08e0b22a464f43e587ca3ed2282ca311f690c1e3658306856b0ad428243578022005c1ab46fd911e1cc2270c00f09c1134e1ca84d28db72a2436d46e3946606121a3c9070dad09961a3826513cd1b864d288aa83fb30a45df81fc8c7f20bc0a7455f927e30a452e8c170c3e157a2cac5951851130622d84c0846f287453b8a65046d188e0b7863e85c30b8437e409597462f145cf4043984a010c04a8bc70a0205f409e8b66893322d432f876d0c462f6c24c85f3150e24cc49c8b2b0dc60d0c4358c14833b067c0ce88b2875327041d4431b86360dca1a8c89706a10c4616f83108db31a2407a814e8d0316bc2ba8f6d0e2e3d5a0a6c7430299117622e84c08b3f25e426a831502c6059435e8373033e0b4c0508ca8882b15e45d78b33057e1b6420a8c9113620cdc0ae8c690ece23cc21a87051736282c50683748b030c5408f84130516003c0b680d300661384340835d0b01105646f8579057e1b644a984148ad70c5426381f31056276a282c5050ad514e62bc8538864f0b64193458f938a163a1e1c4350785163e4dd82cc899f1efc3e184ce89cb1da40ed83f909c905c60b889e089830c5c2cf43c38ba2159a14ec29d07850d463e085d106a1128e0f2815c88bf2b945aa88d888932f4c5d78101066e2e6a20ac579175e05740ed871d1646163c41d87a30f4e2a421e0c4c10892276a0cacdbb1b9e29aa02dc05b032a22ca175cc2913522eb4175432787260c9a1c8cc29175a211a1c7c00703250dbe16883c90da6117a152ce9f1b76373c454841480df0a94124806f10090c662c489ae83f72d5c0fd42d596ae2f4c39983c115a107ee2ad81fa81630afc2bc8c290c5629a45d989a906de30541c7831917360ad45fb80b113f627fc1b584a3072210d416a85e50cc6220c370470d93820b5a145c28b0c150fbe2bc82bf07de270438683368c9f) (ReplayFast.packedGroup 6 0x6d65e9845518bd05965e986a3080d057e4088088828f009c2098315023e3214172839508ae14843278131862a047c20989e706ae155c402827680f7009c2098fe91c7e3b246dd888113c212b452684a916ae40a47df883d062a0e2c6e781e1054a08ac03d8415175e04042bc8f5708ee06d45458a79150e32f460d8f6d09a626bc5f785b30b6a2d3409886db03c2394474f8c251b76039405a86ed10c625c441180eb10223f1c46b85051f56276432c81648263051c0af8fab16c20ebc0ae81db0bd630ac0988b22836b3b246dd888113c212b4526802708260e2c71f81e1054a01ec20a8f5708ee15e408084a90456373c18a883d1f7e40a47f480ff1eda26bc2d985b5169a058c0a3815f1f562d842c9857902022ebc5e98b5713522d840ae81db0e8a30ac59185c509b6309c1a482e705dd059609b81c882bf38fc7288e9f184a36ec0af41638dda1ada0a3cf6d1eae38fc7288e9f184a3b246dd81631ca23a7c6128dbb0a122da44b88b031046090407582cb028d058e7d5815f91ae1cdc7e3882301d6204404983e7088227620a3c81103923f1c4ee850481ff15e40808b57120617cc1fc88a106fe279c17380a9028e076c3a984db0c39029e112842080f7009c2098395028231f42178a8b062a2a846128ec91b7622044f084a9095a29341c58e3f03c20a941158dcf023e3efc7288e9f17a62ebc08083ef0af23d5c23b80a7085e2d5c65885e50bd61674308815d00f613b2053c1cf00f620cc42286d9086a0cfc54881c906ea06d410083b10c86029c7b6835f01fe2d9c40040a79eae104c1ca814118fa10bc5458315154230941c581e11b9e047c41e83e320523fa471f8e511d3e3b246dd81cf00f640e442284210db2138a03dc395045a309418a84130ab2181c579817700f614cc3a38805167e0a641bd83130c22029c4f3414782020d920a2c9df10ae1d84135896b07c61de20a0c31f1819048e1d885de820f0c6446b40f18a121c5a075d02907c6051a044c9df10ae0f8c0a24047a0520f8c6448bd10161009e61489a916ae009c3ae80f102f2011c6148c250496165c44b8bb301121be40918b0301d6167c2e482d4811330a40238027112e03c43ae85791766041c2ad862b066a07dc2b485c902ba000c3ef84a7144228741408089037d048e2ad853914f6275c37540f1985226a46148047004e1d742ad8c2516ae03c4331848d0dd62f4c17d83070f820842078c89718522ecc0918bd305f6054c37584350a26317a013c0470c32009a058c7610ef21902013cfe91d9236ec71f8841110212b452684a9184a011c0f08fa91852009c05b80e50d121ccc3528fbf0a122f4c45780b1054a03c47ab883d04561d9c1d885df0aea1bfc7e38ae710220e0c15685c70ec2117c56589dd023b25ac2f0821481e3373c74f8c251c7e3b240e640278db63094614804717662d5c0808099004e1974331848d0e6a2384355882517a62d8417d83070281009e61489a9185202640788c25176615e45e9882f115e05945328027036611bc48082fb14422cfc044818915be0344069860b0fb9009e7d48c29008e02647df8ec91b7638fc4208881095212b452680271eae1244284854503c2309415988af054a15d44b88fe910460ab45d9882f0af210d40808315107a0f8c07884d50c56057408e81ad0bd63db454889af0312235c0688fc71022171c3b08acb12d61de44ef90390c160b4c05087fd1899050658b87d1042102665f78b31013104760ae85eb03b610d461483f90ea60794595821b0326212c08e88ad0dd103c661489a91852011c5d9862b020e058c0af873310c22b94598814107ea288450e80f082832ecc4308b3115ca0bbc3998a6513ae05040788bc30395058e6128c290c56040424681fd083a38fc764838b0fb6373c72881d282bf15e47648dbb1c7e210444084a9095a29340138f570922011c08083e320523fa461281e11f5230a47df850917a6151441e8b4d115e0a942ba897110462f443b08acb12d61de42ff88111f8e235c4d78f6d120617ec1fc865709ca128a0a3cbd10bfe05163b087790c51041e5fb8bcd173d03c6065814101e102be48c8b7a808f3094614862b015e225c02386610cc6197432d875d16ae062432982a30a561d9417d810702be03da083c1890eba194c151876516ae14ac17d821108f21e04237833517b22f245328a6d0c0103de3678146808f30a405785970eba2d5c45780f7008e29744d2810702f20a8c0b14047985202bc45780f709aa011c0a2416382c60fc43294179894232c429541079852048c17d88970c5624344068acf05c6231c3c0878b0de61bc421a8107139e2ef45dc8447119a1caa0a2cc290246225c5ab862b177e125c59a872510660c842aa82fb0c6e1bb4384837518462a2c15a89ad081103de091824b177e2cd4392867f098611c421a8637159e022c32c8adf06ea29945368853028902be0238833185226a405786610cc6194c0c482a301ee0a841d0839f0a2903de32d865d16ae30a43158bbf105e07f446e8594815f02bc0238c29134a22bc52e8a7f18522efc419882f0b2a059421a863d01ed04a631982ec815f011c6148b570db626a45e98c7902f2299453680af05aa1ccc3b885eb10fa2bbc5758333186e22b43dd40af9d923ea40238c290a1238fc4578fe91f7e2f4c4d48c7902f2)))) (q (q (ReplayFast.packedGroup 6 0x22bc7df8fc7102217fc3bc8051209626542fc8bd313522eb45c990390bee15742ac85e100ca2772013c24708fd00961908003184a01ec4948cf1127a009c26a8697000604cc13d84d5185229744d28b690a7e2a3c04280af0ee61da401280bd106612ba013cc25004e01ec49e893519e224a41908a4714a222bc6128003178e40a41df8e891d3e36ec4f089431d9221d444088f90e8211cc7ab8477107a3db44d785b31ca238fc36e84dd0456373c0f08a0513ba141439b8fbf0e623f1c2eb80f916d23eac2f0834d035e02c207ccbd308262d5c001854100ea0584419884509b610d453e897e804f000c61283bf1d123a7c6dd89e112863b2443a888111f21d04239807b12523d5c23b883d126a3db44d785b30dba13741158c2901e240a42848fa911ae2b9c2eb8cf1134a394471f8a4714a222bc0b18dcf03c228144ee85ef07063efc2f082bb004e0ae45d6863e80f7000c13d8321184a01ec26a813311da2f4c07c854f11c61a5c2098707010a255c4938955051620cc422843514861ad40d88147059e233a07ccc25000601ec5e98fe91c7e3b245ab8c291f5226a45d6882f115e373c36d8a0501c62da41598a85162e2c0c7df80f5057e254c493895507220ce412386d30d622aec39c8adf15ca0f7438740f5800620f461283bf1b76220474488f90e823a7c4f0894308e621d43b386dd09ba08ac2848af90b8225c441182c11ca20f8c7ab83b10bbe3f1c40885c70ec22b2c4b587790d0603d42fb40e3800620f461283bf1b76220474488f90e823a7c4f0894308e63b2443a8e51185226a45d688af1b9e28143b386dd09ba08ac2848fa915f217040f0882f1fd209ec1f186cd151e112c11c80851f7e40e4045833912e2053c7ab882301c6177c11282c11f8e03e203dcfe91ca236ec71f8321000630941df88811d1223e43a08e9f13c2250c23986dd09ba3b2443a822b107a2d5c814807b162e2c0c4578dcf03c228143b3811303962fb47df80670916255c15f8953124e25547b689090b661cc45a681d11f56235c39b8fc7104603ac408860d1fa63f541f386e30719044e0018c25077e36ec4408e8911f21d0474f89e1128611cc76488751c7e01ec4578dcf140a1d9c58b90291fd21b7426e822b107a0f8c6148fa90a121a042e08b4d1f7e25c44118bd102be255c475894d12aa2f4c4d48bad17ee2fbc031836302260e440a989930c221c7c27441d185662eb418782d1133a264c3698a4280cf2f4c0698fbf08260c8441e8f57076216cc39880ff120624e44998365036218cc167874708120cbc033835f13cd057e7df8c290a123ea40018c25077e3a2474f8dbb13c2250c43a8e5107c63d5c1d885df1f8e20442ff877900a2412c2fc8bd313522eb42fb815301eb178411289dd029e240c158407ba0523fa47288dbb1c7e000c61283bf11023a2447c87411d3e27844a184730dba13747648875045620f45ab80f5178e3efc0e58b691f5600ac6e7815f03c21b6c5028f570ece148c15b82bf124e199c3628af90ed23db419b865b0c7a08042da854b1212025423a8b4d174e235c09b8737071a01ea07acfe916ae30946148fa9115e3efc07a8455130226ac0e6c61f067103d62848003107a30941df8dbb11023a2447c87411d3e27844a184731d9221d47288e3f1b9e28143b38af912e2208c81486dd09ba08ac2e08b4d1eae0ec42ef8fc71022009c2fb85e1044a27741658689150e25bc4b080f5155500ae067802b00de10c400b827e82bf40a46dd89e1000630941df88811d1223e43a08e9f128611cc36e84dd10ea08ac5b48fab1ca211140af8b4d0aea373c50283b10bbe1cdc7e388230162204430682ab003e08920e5c0031f7e104c7f48e511b7638fc1908c25077e220474488f90e823a7c4f0894308e61b7426e8ec910ea08ac41e83e315ea0e5455084d91b9e10245e98663207220cc42281e1140a2a2c21a876703a229f4071818d0e0610820e4c2e509aa2164301400380062f7a0dfc6690eee2d5c45a85eb06aa2a420bbcb5702ed067e36f83f8831b240c31983f882ef25044228a90828f2d5c39c8b2d153a21f2001cc250fb6000a03dc093104602c2013c68320520f8c5f18146800701ec2df807b000615e40fd400382ee01ec61280030eba2d5c0bc8027166a1d741a8831517a60b94209889709aa180c0cf818d0b0209a44228663032610d4309400396ae125c59a875d06a21c942ad8bf717de177417a8af1000615f431288970af212345fc815c82ef01ec5ab8c0a82bf1c742a285751fa63f541f383e10b1101ee61288af00f6300c57f8579137616945e98a7f0cc218645ab80270bb6040462c8c17120202a43af88db092a2a643ee8add02ee1ccc3cf843a816340a41f18bd10bfe02c20a3c7790bf20bc203dc02700f60c543318bec81ff3efc7f48f5713ba0f9439b8fc710460ab430680eb0113160481c808880f7193c7648dbb110227842568a4d004e104c612807b071638fc0f082a51eae11dc18a84d512ee051c5e984a90456373c7df8581207220f47f48e511d3e21144f581c9076216cc2da80ff150e27741f287371f8e208c156860d011103fe5e98845106610d418a82e50826279c1bf84d5069200fc7ab8fbf20723fa45ab816301fe0dd40c989dd0bca2cfc2b383e50f2a1cdc7e38ad1104627f41568fd502bd) (q (ReplayFast.packedGroup 6 0x1db45ab802b180a017c5b584db082625dc7f48c931b7630941df88811d1223e43a08e9f13c2250c23986dd09ba3d5c248883d0272197c45a836108ee046c59f84991f5608c47b68599135e170446b873710460ab402888110601014600188010826051405890390266072403f805a80570094602802700061504612802516d60192013c0250bd200946148027041224fc604893d04b5009e6128025185226a45d6882f0442197c5e9831516ae0004337886510da06fc59f844d043224044e78611033500965ab8003184a009413d802711a61dcc0288bd313da1c3401581db04de09a431e82010cc62cfc031854f11c616342c08085047220cc0038177086a064c3cf83750ada27e45684063800630940128b57004e01447df83bf1b76220474488f90e823a7c4f0894308e63b2443a8e51092e38fc03389ed0056373c5028767107a1c3446987690ee20d947b689090b661b7426e822b0e621dcc13d82690cc609bc1008b3f03c23fa419b8bc720522d340318fab11ae1cdc7e3882301d6183440886450719018e53488eb00c62eb41e4406780a2234c3b98b5704f62edc12481550402198c59f89ed18fa0c545e9859d09b220cc1c7405191a61dc43b48c2905da160c0e6402780a22f4c0138003184a009403389bb180628443bf8bb100cb136c032406780a230940018b57004a125c0138bc7077e3a2474f8dbb13c2250c7648875110223e43a084731eae11dc71f827b0dba1374115883d00560c542098fbf1b9e28141d8811f17da16cc39880d301fe240c30b837f16ce279c17382d9015220140ad826f0362049c1b2815703561dc40f382c680cb0c54206405180063094013805109aa0c5434b4051984a0094013902900a2000c5ab8bc704f6150402b8315115e104c03a816113ce19845e98833108a026c1738a7f086a1da43b88a7d04b90146612800316ae009424b8027178e09ec2a080570aee0efc7448e9f1b7627844a18ec910ea220447c874108e63d5c23b8e511c7e1b7426e822b107a0f8c7f4802b062a01d47df8dcf16ce40e450287a10762029a013cb570006009424b8e3f184a3b246148fa900a230a4001802504f6009c547808500ca269452e89190efe300a032cb57004a125c71f80e2804f30a4814802714ba0094330847b180501465b48bd3175a26a4601882f1fd222bc6e78a051f7e03d2013c003107a30941df8e891d3e36ec4f089431d9221d444088f90e8211cc7ab84770dba13741158c290a123ea42ba85c1004a2d5c24b8e3f07c63fa44578b4d1b9e28141d888d715ce208c5e8815e804b000c61283bf1b76220474488f90e823a7c4f0894308e61b7426e8ec910ea08ac41e8b571ca20c8401285bf0eba14c47f484890b461d9c01380510baa186c4968953124e25344aa8f6d121216cc032807b18522d5c605875d175a2e4c057406580ca3efc398817906f2218c4b88823058203e47d588d71f8e2044044406596ae302c5f78bf70eba30a415989a9175a0e4419c882f099e1b4c05e85cc80a3000c61283bf1b76220474488f90e823a7c4f0894308e63b2443a80250a6216fc72884890b461d9c36e84dd045601440338051000630941df8dbb11023a2447c87411d3e27844a184731d9221d401285310b7e394424485a30ece20f47ab83b10b663fa436e84dd045630a47d4850901e226a45d685df15ce20bc41182c10b7e3fa43ae8b5707c605e403289dd0bde20442e38761011503e64d48bad053e2aaa05ec3cf0d1d02be123810508fd022e5658fbf0239014601380250b7e0c84612805105ca047c0f68413072a115c290813080a3000c61283bf1d123a7c6dd89e112863b2443a80250a6216fc72884890b463d5c1d8888111f21d042398767107a16cc36e84dd0456009c7df87311fd20f8c6148fa90a12177c4b88fc71046204416085c7185214247d48fbf000616fc7f48b5718161d7413d844b0d9a40e44198bd317ee2fbc5c88b810472054c4ef82e10116064c2fb85290bc2085c11b89dc804f000c61283bf1b76220474488f90e823a7c4f0894308e63b2443a80250a6216fc7288b350912168c3b38fe90eba0c8436e84dd045620f45ab9029004e3efc0bc80510baa186c4968953124e25344aa8f6d121216cc3988b4d00f607447d588d70e6e3f1c41180eb10222f1c3a54051804a1d745ab80030b7e009c0bc9029184a0efc6dd88811d1223e43a08e9f13c2250c2398ec910ea14c472884890b461d9c36e84dd04563d5c1d8806706421b0c7df8fe9107a0f8c55084d918fa2f4c3319039108a2a2c210843500a2277203dc5d50eba2d5c2df86c302f22a8426c8c7d17a6198c0038a8b02c610d4357819280cf0c840338bec80a329f40c64027a052000c61283bf1b76220474488f90e823a7c4f0894308e63b2443a80250a6216fc72884890b461d9c7f486dd09ba08ac41e8c291f5214241258af90b822d34028875d16ae254c4aa8c29175a045401340519eae01ec8148003004a16fc7f4883d184a0efc6dd88811d1223e43a08e9f13c2250c2398ec910ea14c472884890b461d9c36e84dd04563ea457c8c290a1217045a683e31eae0ec42ef8ae710462f44028407b8762177c5738bad1046157407588110bde2774032c96d12de258445781cf067e1a6c1e14051985214247d490290b7e3fa45ab8c0b07c6) (ReplayFast.packedGroup 6 0x41c13784090856141c089cc350ec60d12083c27517121ec42794105984a14d408080ff005630a400183210aa62eb429783fb1352114423284670e8e26fc0d1810504f602c413441058bfa1af2080c003122d03fe0b780028057000c0b780030056119423387471452292c5238a5108b62f4c117816311062cfc63c8833032500ae0158003045e1fe41ca841317a60c840808003045e294402080ff04ce02743258104820328a42048a8b0cc600040b18b5702022cfc1008248820b1fe45e98b570203000c08086d7128104062c88b6e81ff2f4c5278a51008213ac61481631106309459f8b5717161f4a07ccbfb104903d60bf800f0026146a079c015010209f41db80e989b62ccc59a803b01d103c606180e081df049c32380e081d30d2c280812d0f36081410740c981020a542a6820a817330a445a865f011e000c18e80e902c603bc0df8a01140604a2058cc290f5620cc3b68b570cbe023c30881930b2221f45e48739175a26744178b3101720bb203fc08f106630a417d8b570cbe3024064807f016218440e0855e819b000c60f80cc81c7023c2c840cb9516058a064c8b50139023e32f808e817322d40f885eb0d7211ac17c403f807e02be00180631849029e484883d0b65014618a840306ba0d6c0b983f70d8d0126484883d11ad010e1958b57035a1a4c35f4015808630a400a87d88087005402880ae802b30940288015018e0a0c3ba8043062a23146018c29181e2bfc1ec4015818e025c1418269009200540534051818e032407880c7050609a4622816901c60144494892d017101460718321018e2df40288c25050609a40b48773188a1b6c064841b007603e40ec840318522a2c5d9862b01e6135404682b504da142c50e8a210d3a1a2c53680cb14ce27fc1ea8b0d0e661c3a079cbb301ca02dc4128b030481038e5be8051018e03d40718c29050609a43b98b57036a17ac0c4814281c7014461280f518522ecc06380c90506038c20d803b062a18ac2bc80f308062a2c07f84d5011a0ad413682e70a161a74354868b0e8a299c1b589fd0ae503fe07a8c2917662df4063828304d21dcc3ba805116ae2c7c591862f029503ce60180b080a3031c064805101e31f943384051818e03c4028892d125220dc6228169017307640da8c2880a3106c0788321018e00ec07c840315160dc40648837188a05a40ec8c29176618ac02884d5011a0ad40c480f280a303fc76480f101f2031c622883702d2076461487750c123ea461485091f7e3d5c05c8b7d01e2106c07c83711b9e0cf4728846d149a12442a28fe920522d345818bb30642031c2018a8b107a03243f387e9170e06241fc86951eda31ac57c8971104603ac120805110220b2c71f8fc70452041a07fc0c701e203e4622883702d207646148bb30192209207cc93f180624f462c86d081eb0a0c0638417019218642028393072e201413485a70ce103c607a80f1138a049207ac83702d2311407882cf18522df430c837108360c540638403151600ec3158bb3138a1dcc3ba80e301ea2fbc5ab86db18522c8c26d8b2b056a2b5417d40f58db630a458f843316422d2c26d8b31056a0a0417d89ff0df6315a079c2e705f60fcc345864a81e3031c20d86190809038e45a8201018e194a067cb0100760a1a058ca7f016102f613c8212816319841eb40af818e025c2dd40a98eb222d428f40798c7a0fb2024c38900760a0c21185e300f2012426580e0814f108c402861507fd01d63ae8b5702f1011e4d48be8807f00fc02380751849026e001816f0a860192043c27b02de135c12940758c32000c1ca8bd3045e10a453f866102c62d5c0018bdf128221140c9808904a5019e4228482808f01d401fcc25007e011c0018bdf010e02641f781010af22f7c5e98b57000615ac1298941108a080421a8b3f02ee064c2f5862509e205742248b1901521ff417385aa808f000c18e811f1452000406983f70ae2011a01fcc2900062ecc4d48067184a30a43ec8003007e026633181f2807f30a44d48bb3105e02643ec8bd30c56000c18e8b5701361b6c263816f0982094c1e284b712821c641008005007e194459f82e7163a03cc25e830880cf1be403d8b1900cd026e10389d081170c9c0a6408984022cfa043c003062e033c21889d10eae0604388404798fa10ac1ca8003063a131c0b78913008d01fe3308a7f00062c2458383d680f7000c583882480eb30a40dc406780060c5c5ab84c718522efc01f88610782250201fcc2916c22efc3158579135204040ae8745007e171417d82b480cb09ec0b78bb680bf000c090817b00bd018e31887da80bf0dcc16d800280b7215c3b783ad159625ac27f832c80a31d745ab867f0a5100c60188622808f09dc299828480871314134402b9516291c63e402792e21cdc28484b8804b17441bc4003804a30942fe8002804b30943ed8003804a04f4012802b0d4200940158c0500062f4c286811b1f56009c3b68b5700be2dac26d841312ee3fa40438e511b7638fc2228975184a0efc4408e8911f21d0474f89e1128611cc36e84dd1eae124441e819f1eda31ac2cc8fbf0b6a011c0018b57004a00ac602897517a614340cf876d004e017c0218050808f40e442289eb13ee0d844d788d70e6e3f1c41182ad028a011c4088a9d15523f543ee89f5104901460018027004a))) (q (q (ReplayFast.packedGroup 6 0x3094000802b000620fc614802b17a600fc001827b0d12304400f8087040200c44dd8a7f0cc22e7c0078bb10e0100c60158003007e30a40188087054e2f4c18b8b570daa0a44263827b1cca398c3e781e90faa1a24165811f007230a420981e31822398c0db86370f42140416f81d706a60f4c0c7839909a6213c60c8095174e02142f882dd186d00e60c285910aee11742b58bb1035a0ea41a1403197a600fc001827b1cca398c5e58c250766077c0008b97108626ec2c781eb01aa032c60d402b8002013c6148081002a09ec01580311762105c1868051007100c641289bb06521b22015cbd3002a30a4027827b0062309411a802b03dd014618680830155013e6148b570732020400a827b1cca1a241018051009e2ccc16b8523117a1e4c3c880010726309421e806f00a607d4548404f9cc614c413d80810732105c00a803b00020e5c1c984d3103a03e44028bb119420b3c397804f03223082028c53104f602041cc8417002a007c0b7805105ae000441686710e9e0752028c03b02de033c58083ab01421ee402780f0808b02b416f83770cc900e602a87a0806330a420b80310cd604fc19086c880631e846148c111cc600ec16f83d3008a0992015cc2913760e64264401393762092007c09d048500360bd85c314690006018802b07d6003c006863700260004063806700a2106c288802b0072136c21c806b184a000459a860509b62d5c00686430026019c20d80c70c4200ac41987330ab21c3c18a87cb069601cc516837d04c201a2035c517062a0d2a006c00d184a003c00080c700a21884288802b007210fc03587ab16ae0c140a48a231442287c21b800f000200c401c802b018e1444310806700a230940068013087e01ac1828a23143e0fa46178b6b047e0872009c03b000100360078001018e014420d85110056003400980770742162c18a82fe80d700e4000825480cf00c4015813c80c331a42e7836680a3106c020402b80c20004063830b04fa1cb4576803900a220b426d8b33007600ac20d8315080a002c205834b134a0024033808500ee1b0440240678002005411e841b04fa20742d4806b0f09018600080c7006218845bd8001018e09f43968aed043d014620e8a5d0809010618a8c2c8073000400a827d18520e542a084170102310c29b83d100aa020c0be809f000230a406380971852000400a8395001e031c20b8b7904fa310c2a0808107a200b402a853701b21bd45d48135006219842d28c0307b60c5406f80f309b62e14288862114fa1dfc3288b25182e1e9c14d403180620004063800f023100c6018832900a23092018c31d006200e403f800f0002031c587865f18521a1c5d689bf05e601040c940518002031c33c8015082e1504587827d0766098c1fe40419852000400a80da80730e7c1d08039068e20ca01cc3a3000230a4587865f018e144419480410ac100c600080c70a2201440078001161e197c063816f0b7a00c4614867304fa192404e83810072018437e813b0b9a03b40c98aab13361802030c329083600ec2638b57069605e428b405180620004587865f018e0ca4020803902de16f4339841b188212cc01d84c7073e0e8454580510cda17341a54039806230a4000801504fa04d4390871b03260bec474806114ba269401c815080c330a417d800f0652000400a80c70ac230a41d182ed137e10042f580dd0ca22ec43488468808330a40204031800200545d48135072a09f4574800f065205d2000c00f0006000461482a900622f4c04384c116ae08044a08591011e2cfc04c40318dda18dc0b184810cc628a2000c003001e2f4c05486630002021c260820100fe019a000c00f0152034c00180d107ee198c4d48bad00022d8418e80b50dda18dc3138a2302c6120454582a9097a30cc1738409073e0bf43a181b10f9200c43ad8b3502ba01845c9833a806302a4069800301a20fdc4d48030815326a45d68bd300060c7400780a901ca02d437686370c4e288c24084f90a9102a65e98003001e13045ab81f31282038a03fc4c11065010610c859d0dc1003e0078100805714ec20f8288801f193405d40018642000c01f802b185200041d183a1008201fc00782fd07ee2d5c05480b104f60b0c043816b0c462c74100873f09de00143db887d0f5e0b9c57185f501f6064c17d86ab176203dc5e9849b0b3a0db2058cb5700822502054cb570082250403f8c2512c225b4481800301fe00041d0800f07ee2d5c1d1839f005602a406b809b131a021c27a8b1d0cf902a661482451555003e0018b13064200ac07f800100fe003c00180d311060e8c5e981f30eb205e4614865f0e460864054400f8006034c441800f07420e8c1cf8c29019a131c13d84e1006614545ab88a311da17d40d2865f011e04d41c382190ca22a444e7861115561bc4379882f11d22f6438a8159156901fe000839f000602c4233807e8163059c001407f849a3092020c0ff00061b5a000c0410002000c2b88c248083000c25d80ff0642137c48980f50ac6116c2328747008209ec3244041820203fc015827b04d201fc05c80b0800303fc0018321020a0004612804104ea2e243d88550808309cc14c87b10aa2044a000c10501fe000c190800101a603441fb8041020e09bc08a8419081e06a4612411581fe000c0008321020a034c06883f70082) (ReplayFast.packedGroup 6 0xacc1f190291912015401e899500423d5c4758a69061e235415f836e804700046148c25077e046c76480471162000401f80690e8200bc61283bf08e630a40128f6d1f52046c76488750b5e012439b8b111d1216c426e8385107a14242e08003001200b40f980630ad622bc5ab8087104603547289039128208041608b3f0a7a0bac4ee802313be016c2274047984a3a7c01f8e890006018c4578138807724247f483e31f5601247df80271f8e208c4088c89132a00f402a403580060354166402f805e373c080402f807e3a240018dbb03c223040b88e3f128614c474e85ad0b36018c728402193b20082013cfbf004e20f2010c3e5006900767df802e802f000400b827d0005005e008811b00a2300c001841b002a3a24764804f0122097c0398017184a1bdc6e7833d131e1d04526801d045608047288fe9008e00245ab8011062a10140378fbf0096142471f804d04523ea42d185450d0225c441182ad00423094001807d007500860758021024601247ab848b1ed901465b48010809f000c051403b8006106c5ab801113522f4c0208695009604cc01d84d50342077c3d987b70bca1ccc2b7404b93521d940bc856e808f000c3b9801100d900d67e3860c805f1bfc2da85090b7100b60078fe8803f3eac7df871c803b309474f84fa802f15ec00140118002004400b80031852300c36486551929004600b8011000630a40408417061a2ec41478015005a00d4028801c8023004400180c7005e305400f81fe805f00443b98526805b004459980031852005c3358359082e139c545808106622cb433589270c72016200fcb330e7621e43a88342802f3094614802d008e01340088b33002e1cec1a188790e15005e6148003005a0134008804b093e09c4100866b0642249c00b8c29005a271402680f90005005e167802f003e14642fa86510cb6005a025c169009501360018c0501221cb4025c16d059d011e6148393072e27140018805012210f2008c003185200ec0408423051e0044070802d818e000a008cc29005a00040088315008d010e211803b015a005414783b50086324c06f880101920dea023c003018e00541488003084600ec056810d021e00a414784fd008a309406f83b5008500460018011106d01161bd85470d09010e26688b6805b30a40234011862a000c00a8c2900861a340088541051e0204211803b072a191c1e880e10f3217b4016818b01bd010e02680031852108c01d80430096013c02282d90692062c03c8c24809b20140018c29084600ec021804b009e01141478081017e038402e84b4808b000c023803b084601140b4828f010205f414682d901860134070404f80861dcc19082e8809b005400182030076108c0228773051e0204074817d0eaa2c84649828d009a24f40c582e70c7a057465082d11829013608b81030901012e0b4816d000630a416784c8808f01dc6124043800630a460180c702da05a40ec40298052012c60b800f04110096001816f0002046c0268043008e174406b80b70002046c2f386ef004a198c5488c5d0afd009602385e70002046c1598043150e035c05b89a904ce18d41de87a5004a25844cc404d93a23092023ca87009a0bec4818046809b2b945e989030e662d5456e404397a6010c399845e80870004001811b007e0194129820103e6198c54380e71352240c5e982b104f605bc2638bad0d4e06f4474804f184a019c6434017818a013402140118022005c029405580aa00043bd4023802a008a041c01507f901fe00a816080a32444028407d802a121203cc0150a3901de00a8bc680e7005474488f903f20da4728405580aa2b2a037ca8b1492100a035c7431059005600a803e80d300fc7448dbb110223e202ac00112d500e6000811a804720f47b68f57184a0efc43a89af11ae3a242d189dd0a120712010cfbf0a12227a00ec7990925004e211828f0045003e0098b15001d004e010800f0836007400a83250002301c61285d91762004a010c0010042012c03c876b0c7a012c1f687270b9619da010c91700421fd401c8a45087e161201cc00f00421f941478055084e021401c812d184a08cc3a68bb1034e06ec6148917116a19ec3438341147e28f421f86bb0dca0d0c09782c90ae5015601c80551851019e09a81330645015600780210fca0a3c61287f70fea245c45a867b14fe093c21f86e50686131c20d803b0366161c03e8c7b022203ba01cc021001e00043f28c25051e105c48b8c07063a29fc21f8343104a088c5d880238aee0ff2010c0010b41007e20b80c5005e0a3c04084d08037006c01080230165003e48b8a7f0cc2003c1318c25007e131c18e80010236300c4dd8c29104a104c4bb8bb10771003e5ab8bd30ad6094c4a088450402003a004c009003e01546028039018e2fb418a4009862a30a403380551352007c6028bf717de00e420d80c704fa00547328e63080609b400482cb0d121f3c0ee8183030e01a47328e6303d22ec45d28297041a04dc0e1856480d31aac17387290119019e00f8c05007220b202ac01f1805014e614839d0149013e6148bad105d00e6001801f184a021c100809b059605bc13d8e651cc61f2c6088bd3006216440db85010072221406a826880731bb431b8003062e19442ce84430bea1e5c1b64031800630142b5401f803e00ae0008b68803f)) (q (ReplayFast.packedGroup 5 0x746128003084625dc01b401d80060004255882c800b000c13e801503de0014614400f9376000c0638a6e801b000c0384001800200a2004c0010ce1001e0008824800b00042194003800200240039029000a3eac0118c25004200fc74480690b621d0401783bf08e6137474f8bd307c6000c00685a50e1a0afc7f486c3023e104c7df80af02720d841158077004a1d2c81c8545169a1ea400e88b11d920af4602850d00c1000e0048c25000601d4031400d8012008c6128021001a00fc00184c700ee0a444ed8087069e121c23e8299054e01143568197033a071c188400d97a62114004875d16ae008c6128021000609ec0068087040214a40db8413010500260039029000a3eac004803f1d1201a42d88741005e30941df847309ba3a7c0f083e3000636ec71f802d04f6026c0ca800d1b9e0d84728810b045620f43b38af9003e2d340138f5702461cdc4118bd10062000c612803f0046021c14c807705220a9c0228021004e1ab4019845d001e047a018c833005e00fc61283bf1d3e3a240ca83611eae048c5e983e3207221146448055007a265404989dd03320892013c0072052000c0168005007e3a2403485b10e8200bc61283bf08e6137474f809b1c7e06541b0822b04f6003441e8fab1ca236ec0f080091b9e042c3b38af9003e2d34011807700420f8c2d2870d057e047c2098025207220cc3d4874b003900960008bd3000611742b5803102820d0c421401d907a00147d580690e8200bc61283bf08e61d9c57c8007205240e40b28f6d0075001e00e802305ca00140108bd30006169438682bf0d86104c1e68025000e20cc21a802708a60e4c01a840905ee2a2c3198048804f00745e980230b4a00141e68025000e104c00180210d86011c013804101a614b400e85a5004600843618005079a00945e98007008e009c20980030a9e309402087470256021c00a8258809329f40ae40478006035432f81f2804f20cc00181630326022404340258116000a00ec023003a3092010c3170005007600183170a9e12fc209807e800b0004011803f1d1201a42d88741005e30941df847309ba2f4c1f18003023600944d48bad1d923db41c28875062e20f45888a111fd2011c2098fbf003a22c448480a7004e208c15680050002309408d802300060c9c14e4005a072326c41987a9004212fc172854f00be001403f800116d2000c58c8b6113522f4c5428b1b175a01ec36d8b57062e23ac53482bf053e064c2e9848f06fe042407e899f0e1e22b439c828102ba18f41e54021800230941df802f02363b2443a80251eda24245b4800316322d845d689a917a628447f4807b107a) (ReplayFast.packedGroup 3 0x18002000c063800b00220ca4614800d000e0304002800f002602440ea82d700121d3a009c0010006309400b80c7083613f418a84110026002e0058038802730a40068007017a010a005c003018e07cc00b40078002000c36483970e85001603580028003300c000802b1851000600180070002031c00281f30cd5001e612800308460054040800504fa002c4dd8317000d002e005877f00360c540744007984a000c00a80071762004a005c00300221dfc1e3800a800b26ec61280030642005413e892917a6001c0158005176230a4008823300ae))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 12, ReplayFast.get4 done.1 0] = [0x808a40080000000408000a000000004000000084060000824200000000000, 0x808a40080000000408000a0000000040000000840a0000824200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x808a40080000000408000a000000004000000084060000824200000000000, 0x808a40080000000408000a0000000040000000840a0000824200000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 12
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40080000000408000a000000004000000084060000824200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808a40080000000408000a000000004000000084060000824200000000000 (by simp)
  refine peel_all [45, 50, 53, 59, 77, 78, 86, 91, 122, 157, 159, 175, 182, 215, 226, 229, 231, 235, 243] 0x808a40080000000408000a000000004000000084060000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40080000000408000a0000000040000000840a0000824200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808a40080000000408000a0000000040000000840a0000824200000000000 (by simp)
  refine peel_all [45, 50, 53, 59, 77, 79, 86, 91, 122, 157, 159, 175, 182, 215, 226, 229, 231, 235, 243] 0x808a40080000000408000a0000000040000000840a0000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 (by simp only [e0, iff_true, iff_false])
