import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622bc54831)) (.fork (leaf 0xea1742c855) (leaf 0x122894))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x15a29416825)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x110a1f)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4528a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x18628c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde1ac3184b) (leaf 0x134838))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1a432863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11620c05803)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x17a2b45288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722d459895)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124898))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x1021f42e83d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xea1942a845)) (.fork (leaf 0x1be2844f897) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x116a2b)) (.fork (leaf 0xf61dc3a873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb8569236)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c698cb)) (.fork (leaf 0xe21b43584d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3945a8a5)) (leaf 0x1422744c821)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1181cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc8589310)) (leaf 0x17e2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1762d459893)) (.fork (leaf 0x1aa1642a815) (leaf 0x123896))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635469853)) (.fork (leaf 0xd219c32829) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x118a2f)) (.fork (leaf 0x1021842c851) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023fc78881)) (.fork (leaf 0x12223c46889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xde1ac2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4561234)) (leaf 0x1ce2bc53827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13623445883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f899) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1d232463889)) (.fork (leaf 0xd219422825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x2022043e841) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x73066)) (.fork (leaf 0x1aa2744c895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1622b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8c5)) (leaf 0x15629451883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3446684d)) (.fork (leaf 0xd219c23827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c72869)) (.fork (leaf 0xee1cc33857) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x121812)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e22c457831)) (.fork (leaf 0xb215422815) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e88d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1be17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc778bf)) (.fork (leaf 0x10d18f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb255d2b8)) (leaf 0x1ca2d4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15226444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1131c7)) (.fork (leaf 0x1ca1d432863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12222408809)) (.fork (leaf 0x13225c4a889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xa213c2684b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x5702e)) (.fork (leaf 0x1aa2744a893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xba56d236)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2344580d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec578ab)) (leaf 0x1822844e821)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da3346588d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762744d81b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa1d42a845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x104a07) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202304588a1)) (.fork (leaf 0xd619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c460881)) (.fork (leaf 0x16625449883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c436869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6565234)) (leaf 0x1d22a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21642b849) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1962ac45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba36c4e89b)) (leaf 0x1c22844f891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x17e2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x14622c41803) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac3184b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca35462845)) (.fork (leaf 0x1c61cc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f18d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xda1942682d) (leaf 0x118629450))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1be36c6b8d3)) (leaf 0x388590aa14c29051822)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a3144684d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1422741081d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc33837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xea15429845) (leaf 0xce595242)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e22c457891)) (.fork (leaf 0x1aa1742c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x1021e434839) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746689d)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb155b2b4)) (leaf 0x1ca2b4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15224444809) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1a432863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x110197) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2d459835)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c69853)) (.fork (leaf 0xe21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc5089f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb956b236)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a2344580d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x1c22844e891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1541a815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x120890)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42e855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1e635469893)) (.fork (leaf 0xe21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x10218428821) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023fc60881)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde19c2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5563234)) (leaf 0x1622a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21642b849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15623c45883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14227c4e89b)) (leaf 0x14227c4c821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf21d42a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x17e2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1ae15c29847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x20220430841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20238440861)) (.fork (leaf 0x1be27c4781f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2102202402803004)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e639471863)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ba36c668cb)) (leaf 0x15629c51883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e23a473869)) (.fork (leaf 0xee1cc2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xcd593242)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b448831)) (.fork (leaf 0xea1642a815) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1021842f821) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x11318f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfe1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x1ce2bc548a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1922a444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd618c2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f89d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x1722644b889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xea1cc2a835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea2d459835)) (.fork (leaf 0xee1642b847) (leaf 0x12581a))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21e434865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x6d05a)) (.fork (leaf 0x1aa25449815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742681d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19a2744888d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x340380600a113c26048020)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce1a433863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcb58f240)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5)) (.fork (leaf 0x1a62cc49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1101df)) (.fork (leaf 0x1021c434831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11b806)) (leaf 0x15e2b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21642b819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be36c4f89b)) (leaf 0x1822844e899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2744d81b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61b43582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1c5)) (.fork (leaf 0x103163) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2444788b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1da1b42682d) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1d239c728e3)) (leaf 0x16a2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0xee19c2b837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcf597242)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822c457831)) (.fork (leaf 0xba1642a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43a859) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e234466891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2744d895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f4768dd)) (.fork (leaf 0x15e27c4780f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb0d5a2b2)) (leaf 0x1ca29451825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12681c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13224444809) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3182b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x10d197) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 114, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2d4598a5)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1161ef)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2844f88f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431823) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x16a2644a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8d6a236)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c578a7)) (leaf 0x1822844e891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a23346584d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d88b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120810)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1aa1742a845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045f8bd)) (.fork (leaf 0x1021842c821) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc70881)) (.fork (leaf 0x14224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4d62234)) (leaf 0x15229c52889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19623445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be35c4f897)) (leaf 0x1c22844f899)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1de2c4578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xee15c29847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2022043c841) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1b435863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1b23542c855)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c31823) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c6b8c7)) (leaf 0x16629451883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xee1cc33837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x121892)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822c456831)) (.fork (leaf 0x1aa1642a845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x10aa13) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x11018f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x15e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21642b855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3182b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822844f89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19231c62889)) (.fork (leaf 0xca18c22825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1422644b889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc32835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe1642b817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1021fc3783f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba35462855)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1be27c4d897) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbbd702de)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2744888d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec5a8b3)) (leaf 0x1c22844e821)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c31827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa15422815) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021f43d875) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x20230440841)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x20238460881)) (.fork (leaf 0x1a625449883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021c436851) (leaf 0x139842))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb6d66234)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17e2ec4f89b)) (leaf 0x14227c48821)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1622bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ae15c23817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e634c59873)) (.fork (leaf 0x18622c41803) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xf61b43584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2644b893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2781f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8d9)) (.fork (leaf 0x11718d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xced96242)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc48831)) (.fork (leaf 0xea1642a845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239454869)) (.fork (leaf 0x1021e42c839) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19224444809) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xea19431845) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x18620c21803)) (.fork (leaf 0x114197) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1da2f45688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x16a2cc52895)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21c434865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2844f81f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c632c61883)) (.fork (leaf 0xe619431843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x4f01e)) (.fork (leaf 0x16a2744a893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61d439863) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb9d6c236)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xf21642a819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2ec568ab)) (leaf 0x14227448821)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19a32c6284d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21dc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc9d8c240)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1742a815) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045f8a1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e460881)) (.fork (leaf 0x340580a012223846010) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c437851) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b819) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19623c45883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235464859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2ec4e89b)) (leaf 0x1822844f891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda1341680d)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e638c69873)) (.fork (leaf 0x12622c41803) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b897)) (.fork (leaf 0xf61b435863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd219c32863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x10f195) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10e18d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ba36c6a8d3)) (leaf 0x16629c51883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcdd94242)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1d42c855) (leaf 0x123816))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32849) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2744a81d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1161bf)) (.fork (leaf 0x1021842e859) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023fc7e881)) (.fork (leaf 0x11518f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10e1dd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x1ce2bc538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x11e23445883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17a2d44e895)) (.fork (leaf 0x14227c4e821) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x19222424809)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1be2fc4f897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x72064)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec39863) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x15e2ac4582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0x128820))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668c5)) (leaf 0x1141a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcbd9031e)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10f1b3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124818))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1021f43d83d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda19426845)) (.fork (leaf 0x14227c4d897) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x85)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1141df)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb7d68236)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c698cb)) (.fork (leaf 0xe21b435865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da394568a5)) (leaf 0x1c22844e899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10a163) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x1622b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x15e27c4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122814)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x294c50b8a8489832acc5268a69096512e6418880b113512ce5218ab2896326dc4dc81d4893b1c5c552449b9322265455f4493929a124a24ac97912e22afa249c94f03bd124638d8aa4891f0db40e2448d8f1e26e43bc448995521fd45b187ee890f12a4558849f09722abc5338482890b17d42da4483916a11fe4f689c288f70fbc1f681c488cb09f45848278887312944da8aae88670fac1f481c4885f241c4b5442d87760f040ee44299e823d4217fc2ff1b4d104e17f8da488230bfc6d1440985fe3682201c2ff1b3d09261248cbc8803092465d43f1849232e21dcc249196d0ea61248cb4832f065c65743a5832e32b21c1c19719550dfe0cb8ca886fb065c653429b853632421bdc29b191d0de614d8c8c86c70a6c6454361853632221afc00b19010d761878c2886b70c3c6134359861e30921abc30f18450d5617c8c06860b0c145fb4353860a2fd2183c30717d10c4e1838be685db2f6418982ed17950d461898bc6867f2a8c463433d95461b02193ca9f0d690c9654f867483332a840cc432386d2156a190c6f5109d0c7e3c687f2863b16241a683ac86371d5c3ac8abe862f2abc45989ed13890c460f186ab121e1a7a184cdbb069e36f217fcd9b0002367217dc21b15510bc61c6805707290b8e5ff809118010a6e64281e5190d065e6518ca5032b06543c88197156106560ca8aa8849b324c5808c94849332c40f88cb2824f31c46378c4315f23112005c00b18d63162005c317024e0c3c615830d183a0c24606830517fa0a6c12682e305e20bec124800b1e9e3d345c6400b80162e6a124c24917510bee17d8bb285e30bc45e042e385c62f42126c24d17c10a6e17f8bee824f0c3c18682f9060a0c1c61f8c41185e30a460c8c1b182230245fb8be906220bb414d8bc917962f145dc8127176d0c465ec8bd506210c5e187830d05f2315462b8c43188a0c5461d8c291836301c5ff8ae318010c566228c43185a2bcc617431386262ed40f08bb686270a6c5dc43118e522a9a187cc1f03de3082186c2f90612302a17cc30d061e0be4176829b17b62f745ea8bc917962f145dc8125176d0c3e1838bea861b0c145fc430986120c1c17f8bec86130c145fd430797c6000c5f2430597e2078c5f942ff849a0be45ef424d85c609345e742e385e20b8c5df42f185f60bc45d842fb85f60bfc7a68f4b17150bfe0058b9885f709245d342f9849a0bb45e6424d85c609345de42e385e20b8c5d742f185e20be47a58f4917110be60058b9685e309245d242ed849a0a6c5dd424d85c609345d642e385c60bb47a48f47170d0bb60058b9485c709245d1429b849a2eac14d82e31e8a3d0c5c142e380162e4214dc249173d0936126829b1e8e3d145c2429b80162e4a126cba104932a845ce400b953a2e3a004c009168e002a10ec009168a002a108c0091686002a107c0091682002a106c009166a002a003c0091636002a002c005159e001a0f8c005159a001a0f7c0051596001a001c0051592001a000c001158e000a0f2c001158a000a0f1c0011586000a0f0c0011582000a0efcaa3153e2aea0eecaa1153a2ae20eaca9f15462ada0e2ca9d15422ad20ddc00b153600220dbc00b153200220d8c00b152e00220d7c00b152a00220d6ca8b001506ae541800a8353269c00541a791ae001a0d2c8d5000d068e469800683432344003419f919e001a0c4c8cd000d0606465800682e7228c00141659142000a0b1c89d000505863cd800682bf1e64003415d8f2e001a0a3c795000d05163c9800682871ddc00141418ee6000a09fc6d3000d04f6368800682771b3c00341398d9a001a09bc6cb000d04d6364800682671a7400141318d2a001a097c691000d04b632c80028257195c00141298ca6000a093c6510005049632780028247001c32680048243001c3258004823f001c3248004823b001c32380048237001c32280048233001c3218004822f000c3208000822b000c31f80008227000c31e80008223000c31d8000821f000c31c8000821b000c31b80008217002431a800a82130024319800a820f0024318800a820b18ac00441038c520022080c61b001103c62cd800881df166400440ed892a0022075c48d001103a61b1800481cf0d8400240e386be0012070c35d0009036e1ad8004819f0d6400240cd86ae0012065c3550009030e1a8800481830c9c00040bf864a000205ec31f000102e618e8000816f0c5c00440b5862a0022059c311001102c60d88004815f06bc00240ad835a0012055c1ab000902a60d48004814f069c00240a3834a001204fc1a3000902760d080048133067c002409782ca0002049c161000102060ae800080f302e40024077816e001203ac0b5000901ce059800480e302c4002406f815e0012036c0ad000901ae055800480d302a40024067814e0012032c0790001018e03b800080c301d4000405f80de001202ec06d00090166035800480af01a4002405380ce0012028c06500090136031800480970184002404580be0012016c05d000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xde41ac8c7918f6049c5538c5918be31241838805985a30bc3f8c6f915590d661ac8c588fdb0dc41b981c485f32ac42fe8ab103260be23f5caa510b21acc24e47e7954a19bc30e47e3955a25945ba86988fc32aa40c3822904491f6667987ff19e915162a28aae8faf128c0e247d580121854317431f95521fdc18f4147955212240a387fb03bd1dd63ba8bd686b30d64631459f8b3e3c523e9c59f1e250b8e1718c028ecb1d9460947d1807a017c1c746cd850a0a0c0ee83350d9a0e523e7c7ed15511ee612f8b0304c51ece0bd80b104c11ec670683c31c1d1e9e55689810c9a259c46e81d48f370e34067838e8f33201c12281df0f2f00140ee47959b020c0c6bf47939a9e34b469a479192fa25dc1b4838c8f0700041f087628efb0d342834777872a2b4c1c8471f8bfa026c139422384462aa238bca53149a2afa380caaf14ba0ce426f45598ab22cac2a84495955a125434c465b955e0ce42ee84de8c1317f413943cf850209ea1afc1c305a60b221adc2d905890d562b1824703f50c560e182c4861f05fc17281f8861b1a0c1d942f98b2a1c5a14dc1e10cb50936227844b1579092670683cf1c1d065e556896916ee259206ac21115da10ac304400b849a1ddc1248197060a328414d835b06aa002c17c830d061e3204641831506be30bc6168c7118de2ffc60080d50e022a921afcc0718360d7c6178c7118221c7c553435f9852305c6138c3d18a23164633435586aa30dc1af812718990d6e1af812706b63144634800b19051dde0e48cca849b337466d8777049a33323bbc305193a0e94200837b83923322182c37b0eee0d64634830506b6314a3bbcc7f06b2318c62c4359860a313c6268315060f0bb4619430585da0d5461c42ed86b21ddc3be8305060e1dd4176477d85c630123bbc76518291dd63ba8aa717aa1a0c5e9477595522f5402d8bd28ee736340038d8e8ee337240028dca8edf375c1ba8dd88edb3a142408e868ed73b942be8ee68b3f167c78885cf1e1d167e2cf8aae8ed33cc410e8f3286bb3ce40048f3a86b70d5461e835d0eca0c3460c435586b61da417183548ed31d9460b41c9997e07246604767850a023412f42a99a820aa46a14765981e0294608476198de31c43b3876103bd087e1f0832d084d086e554821b013a087a3b1c34706e20ca23afcab3121a1c0a3aec6af105d149e76585271d991b5e36b86610cb51d6648a86a90d3d1d5e0ca80a504e51d1655387070dab1b5436b81d48e772abc4e28b71138d1cde1238abc828f2aa432c81470fdd0f561ef83d503b91cd613d827301360774148828b15791cc62fe87290e5f1a4c395c09b03b91ca60c58694833309e4139809f03310c8e2c483228e4f173c55747258b762aca38dcaa70dea1c6643f87388e2f0d3427e470f838615c40fd415d92222ab20a2caa9028a05743f645cf94b2173c5594707954e1cf409b87058e92077a366c28105060a1c0ee83d10d9a2af2381ca551352291237fc5610ada2af2374c71915491b7e57282608da70a0c0bb82628da300fc07f46cf8baa0a1c12f46cd8ac20f4c1ca46cb850605ac1314511955e15a425084de8a1f143c28881dc8d93031406381c48d8312dc25a81c48d77158c2b78abc8d6b12041db46ad920224140ef4137954e1cf409b87388d4310b41c7469d858a0b3458c884e8b93172424f85be8d372704557469992d62ab234ac28304f51a4e1398279013e1a4614281dc8d17217c4318aa508e21a2604780f48d0f1d8c3b28abe8cf327bc4f589e913da077c3ae875f157d19de76589f11d9919d64b78aac8ccb097456f82608cb31fac55446578ab22cb42a946558bea16fa21cc4390aa5194e55689230df6259214ccd410532350a29ec9230a79194646d81d48c9b2ab4490864c8c9f3c5c3008f188c9b236c4b3464b8fe62d343f84649956216242ab46478bba107a110cb05044118e64cc86388c8b33e468646439a820a246a146418e961d34310463f895218f62c485508a5b14b455e463b8f461dfc3bc463991122a3231bc5511672155209ac135027a1cfa107cef9041e3bea31ace5908a6396a319cecb1d9a27ec4fe81de8c630f8c2dd462d9c62390a315ce91041a3a4a314cf1b0c5116762ce8f248c531674791462793d627a455f46258db61c52286c79d0f1e1432310ca6f14d22afa30fc9e31561181e303873e8c3b2a9442f86d90e29186e38187070bf2181e5a687408c0b29bc4428a8c8c072ac44ef8b8113c517e638187070e7d17be36a869e8bcf1e140ef45d98b220eca2e9c5cd0b7516e640787788b6b17342dd45b1955a1b9c4b545af88462c8421245a99552164426845a58ff21ff455f45a19d96144c766459f9e1e177c788459d9e3e0844790457f8afe2a9a2cdc5891561166640d881903a9153e48f854e8b2f2a9c382870b0e7d15fe39c8b550e75152e2a58aa48ad72a9442f86d90e25157e37087128a9f24740ea4225844a2aa22a6c7eb16ca1fb22a5c71316aa1c422a3ca6b14e22afa147cd41051e350a2a2c8b714aa27022a0c503164e141229ec92103a914ee10886088a7316e4559452986d60d9c0e245179552064c2c582fa891f0dbc247450d83ca20543be87788a172acc40a850194b628fa279caa90f1e1faa277c451089a0772270c44f0bd6110226cc79d0919134610f8aa8898b) (ReplayFast.packedGroup 6 0x96a438c97d12ee25ec5528571007e0e3a262c6351cc50c8e2b38499064508764bf821d10e2131207ecaa501fa2b8407b48d58ace0da42ab48d3956217f40c884fc91a33ab476044099d4239f420448cf9cba39b2464ce371c9122467098e2886130c246fe48699bd237f23b9cde91c051dbe3b9876e8f33351c6ad47759a8e35821d4c3a91a611dae68e8d308ed3347469b437d86fa34320e4c1c919d5100e6688cea86ff0724672435399a23392184c30906a60dfc2018db086130c246f5435389720d4c46b8d72897312e446a8d5c897312e44698d4889730ea44688d3287530ea44678d1e87530df43ba8d0e86fb0d841d48cfa86c307241be8ce683930d840e48cd2810b12044cd407b83c60314042807a800f21a400384b88d8b200411e87988b731ea44d681e50f1e1e042dc45ef923e1a9c0f188170d7e17ba31dc1e51366206431d467b912219ea347c9a10d1d1a3651088c88c332884346459f95021b12245ca7f131d056e245815a81a7122c069419b8c32066a176c2ed12090c4e1768c5f06261dac63b436185da0d843b48c60841f083c2cf4901841e2402478c8f1120125967648ed692b33b1c76b49579d923b524aacec71da9254e7538eb892a33a9c75b494f9cea104a4a6ce571cd1251672a8e689287395c73349419caa399a49fce311c8924e67048e1e926f382c70f49359c163882498c3f11be91dc63b88df485ff359c17f492d9ad20bfa46ccd6911b124a669e8d50924b34fc6a9491d9a2a34a2488cd171a55002e0058d06921f002c682490598be0d82176c90505da30d2482cc3118950d76794835c88033c9c1ae43a59e523cb21bdcf271e590c161828cee86a30c14676400b860a002c678430786a23352182c90506f610041d28307060a327a482c35119b1240e1a88cd686bb3cac1ae459d9e3a16722cfcf0d0b3d2406785859e8fa73c243e948fb9e0e1f4a107cee3041d23c6770820e8ecb3b7c3b2476d9dba1d92338cedb0ce1104e741841288233a04208462b9cfe18ac3b68e8a8c5718ac74b43f19b6e0fc23b8cdb907e10ee66da83b8870736cc1c1476f9b5e0dfa184c4030ede1dc46d683091b7d1dc63b88dcc8edf1dbc6ed42ff9af60bfa46ccd7d05fd0d8e6bc83628f2b35dc1b143579aea0d5a3b9cd7106a5100e46b84030ee635bc3ca8d828ee71dcc6c848d79ab223566a288d39a5e234668d88cf9a161dd667b83a999c60df60e48cce86c331d418941c98ed607241d4837d192e31cc1b041c98392330a3b5cc5d0ed330c462342e3978a0b8a214cbc305c50d76214835d0ed23cda1aec35d1e7d10a6214876b0ed23cd23b5c35d1e79083e1078ef70ed63bb2107c20f1e011d963b28ef50ed63baa3b2c20f1dfd19c63388ef30ed63ba2338c20f1df9104e209876d1d1d104e3158e9a882310443b68e8c882318ac74c440988121db474444098c563a521f8c3f108120c246e344098ee237521f8c76f1bc50ee61dc83f1061237121f8c7711ba50ee63b78de087070e0c1dc83091b850ee63b88dd087071dbc6ef437f86fe0e0c1848dc087071dc46e7437f8ede377217fc2ff06fe1e546c5437f8ee636621b1c41306c61e546c443638ee6365a1abc41106ae1e546c343578ee636521a9c40906a61e546c243538ee6364a1a8c35107e20c1c64d838286a30724663431386260ee41bf836319310c4e0e48cc485c70d5c3b282e306a60c4c1a88774895f19c40208aa4894b12bc55884a5135e2aba466ceef0b263bc2465ce7908e639ea0b3c1e5039a06340b348c785a605f413046a583860d6a34fc1e30d4a1a7a3b1c1e3010601ea3acc0010ec51c0652b87008dbf078c3ac46d3850605dc36f86d28daf078436b48c583c6028403d470383c601ea34ac70315651a1e0c386948cf327a44f586870cf118e60f1808507ca01ea004c0090c7122fe0f185ee8bf317e455346058012181230dc61b154d2236181888c91732acc52b89b1147d12360f2848c89b3079426c48ad900208f46388c6f0eaa1d3c3cc814d154922a62218b270889229e37d881106211c56552871516a21242452caad12ce2d744b748a383f62bf40fe4135826a2a9a286c9b90a1902ee0f780ba8fdf1fbc55447f58fea2aa22dec5bd156513f627e8ab09137001c44d47f38fe62aa2450c0011151227e4e18aae913b277c558489993ce2ac244bc9e1156108461088a7c912b001446c489393ba2ac2445c9e51561188e10e862281f303e455247138e262a92388c7111549222638a8aa486530004194433d814a0cf234bc0030d2d221e4b78aac910b259c556488392d22ab226fc4df155d21e60f28166892f083424b487783c601ea079c0f3154903f607e8aa481eb03d455240f781ee2a9207dc0fb154900be0f0802e90cf25b45564365800a0d92273c4e7155d137626e8aae89c7138c55744e589ca2aba27fc4ff1561141e2838ab08a0b141455845038a062ac20d9c1f103651de60f287788633001c18c486392ca2ab242ec9c5155d21364e38aae909727245574849843a2a12423ca43156521160048a8c908728f45594831937e2aba416ca451565202e5208ab28e8728fc55945b78b6e2aca39fc73f154d1d060f1869e8e7b1d0c55347398e722a9a317c741154d146e39e8aa68a2b002431743798a2a146c55e4359955e28442e7869a860f))) (q (q (ReplayFast.packedGroup 6 0x2e242ce8eb315ea3b0c3148ed10eda23ea214c90513710dfe1bf88cd15410dfe55788cd1d8a25945a68a4c86fb10a466f8aa5152e31141bf8aa90c8a2ba41be48cb919a232c57b8e1d1c5e385c55a4307885233845548ccd04620c1c6748cfc94a723344658af714a52e464668a4c929f232c4a7440995ee232c2044671919a19c2315c8cb0c55240e21489028edf29ec3b7438394f60e0a1dcca7b077124c653d893086a310a41a842e388520c1a0e4c2e308520722182c42906090c26171842914f60c221d4c42905c60ea25c7c2e308520dfa25cc42905c612e25c6c42905c60df21b0c42905c60d82093c42905c6049a48ec00b12392446005891091e32334478420f919a083a480c8cd12011d9646687648edb23343b6495395ee254a4a8caf712a1104646584108827232c73b841297172bdc7514b8995ee3a925c3c19110f12e1655686ef1246218a029c1f900a607fa0e7c1cb039e07125c1c1d703b207122adc5571626156a5bbc6431a99256e553811d0cfe1c1a41ac95b105920ce41a883303bd2dc6593849715792dae16c81c303f125f62c5818f05f5236601f82e512f91dc601a80f488b70c0c13c445788ae116c55e436394f6232c57b88cd1a5a190c3b58d4b0eea35941b188d907721dc46f889391c0a18b470d89411c5e253c71f89511ca2255473188f11ce216742088af51d4a18a475988fb1d863b443b64b67811e177420e45bb956617d42dd4b6598e21d3c63742ed9c6618d417642758bfa064c13a4b5d82fe1e241314b5b935226d44264b57920a075445889ca96a307445a7c2fd05912d367688ed30cee3af475f4b47916a077a5a2cecb140e3b325a1c5710386154c59d855496830b640e182ca966f2c9c1c74b3585ca03d2593c3bd077e2af2592c42d06860eda590c8dd163f25dc4424b1b8ae206e42ab4b1981120a141314689954a00fc238868896232aa417e8b0d8326088a544c5dd15112c1e4098b0185fa0b2a57fc7b11c352bee3d88e1695f3167447d862915e9148e4f885231561243e1a786b4801710a4487800b0462337a005c35100152bde74e84a51d3d10a6649817f19290b8e214804305c52bd6797835c95e7070c2c4855c95df1bcc340866695d72a9406382d9006603d2574c7d919992b9e558834d15c7162427e4adf80662b6e2b4817d03f100c60248031005d281e5038a0503bd2b66235847515792b5623988a495a712044cb8446959f1bcc340829a8ea71d4c4454acd915e1a6a064c0c911092b2e37786f303a92b2655287490cda28e4563cb4f11112b163a5874d157d28e651c8aa4808f00c4023802e95872a943a5886b09212b0601b802e8a9b028403d40958a9a2aa203ec09500f91d4e0d088928ea31d4c3a88abe957715a42a94ab989fa14141a28ab7815e077255ace2d14a739047288a5287930f240ee4a7985fa29e2555c7f703bd1fe63fc87ee95433b144b28a4d153b3b4476985a11d763afa544c08f151115de3ec8ce106a50c4e2bb85d70c450bb671d8e4d1cbd049e176812706252a6e045896c9533010433780f4829f053c18c4a97885201041714a959c2e2a4e6f68e0081f33b2c5038ecc80a303e402880f49523022c22885ae846333cc1188cf488bb396422e8e5a82c32aa43c6888b02c21fca547ceaf1d7d2a361bd8400951733cc4038cf4951305f412d4a8782fa1392542ce331c752a0e679880119e92a0645b89ca94a72534262894f1ce225442088a5282a731c4637814d02a6077253fc77903a929f67288e6280fb01f443b4a7b9b520cec6d54a7983a20b0a52ec5890ab529663c081d494a725547528a4d1d6629467618ed0949b23c43b6859d11f60dec314840094871e743d081d49483348469a4a3d8d4e1d020afc69b02be212a32fc65f053528e633687490dd128de0e18a2f8ad2195a516caa70e8e1af439f4a298d7e1d02513caa5130e19bc512caa50d6621bc38949ff83a216442a8472790be27fa2f0c5e10e4d288e55287470d5e12724decaaf136a26f2510c9751306189a50fc571007e0e3250ec277160a09e250cc1d513ca0a6a50bc99d0445284e42b89ff8f3e213a0abc5930aa905560ab8155157927ce331829a93cf0a0c0c389a093cb1eac3d481d493c706fc0e249e1814a1ce24efcaaf157e189c505885c93bb0bf416649d78f4a1e8c0ea49c9955212243fe87f90c41199e333829a938f0c0c0528738938b0e3c58f839293870a1404d8276827f1bd455288590e8e1abc4c0849c827304e409f873e93832a943588747093926fe37a8aa512f61ac43a3885f093926f6557884b109a22cc3c381de937726ac4d681d4937322bc45049b785d62af211bc5f50c02210a119c233046e13ba4dac9ed13de077a34fc6b90d3d26be252849909522abc4d3ca570e852696116803d1145268e5728424934309ec576827c84432aa411084d08b9f17342e787428faf12843eb4689954a0b94344499d85ee0c2c55e499b865a0ca24cacab30b9a1c922e9c5d31565264601b8968931f0cc4194498b845208b42774985831a21e24bec57902fa25be0fb8b0b03f125b6114822d03b925ae047841e92d30ce42bc838c8bbf23d447e869a8b9f173c2ef8aae92cf0b940b781f8887326a421c8567155d1bb63768740923f2d2c552804108e6023c07a4905936226cc0ea48d782de) (ReplayFast.packedGroup 6 0x29fa63bc6e1062131d65578789116e20c64188b7d0d351d6e2f08a5508451d563aa875b03bd168e2f085a3108d2e1e2568b8698e7023c172825a98db164c2c4888a98d7022c0798077084931a646e865e94bb12a452e4c67955e227c5b7884c98cb08bc1158abc98c70774348808d18c301bc03980670175317e67e87d918bb33342018cfd19fe08c466f8352847b05dc11e81fe98af2ab437c853d10c5315636c884e98a70b5436482c498a3098460580ad085912be257802e80b7016c5534c4f921a2ab2626caa50d621d1c3744b47955e29544da8b5b17921e145a34ae584c208e65728262846b08d411c84ee98972ab448c899710c531262128ae5084d311e2ed8622988312044cb84ef11512e262c9863696632acc2e58b30924b24946968d38966f2abc52b869a96030f9c3f1413d911204f43894a6183a22c0250bc6ff166d254e554844f0896262c50b4951955e189c55f8a61113d104e20989528707104c4a8435786ae0e0a1a8c3511a0129ee1828d0292a72e244a943f197123ad21dcc3b914f60fc46fb4c3f877237ca615c3b91be1104673984108dbb1b7455346f98df22a9a37bc6f7154d2d5e52a8b5695732ae4558478782361e1a214c1150851263e3f681c50fae263a5adcb5b155d05860b08ab097bb120461e8aa6979b261c61546eb818e1baa4b5c5dd12d52cd62f08bcc95df17845ee47a18f422bba4adc11b12b519a63318aa50cd22cd2590cb21155925f60e6897c8ddb204435586ec947f2acc52a89a9147d2e5e1f280a1010e1c0a241c483155d0db61b684ab172d1b5e34086d69453246c51449b1924226c2289c5310a252a7e25083e106621d62189c46f06250c9e048832691770cec54f88ba8807240c2014c3d955a25ec36d86989877189c33c886b093930e6539882c986f296c4054c358b022af2619c4ab095a0712618c8130e8530ae3598c2a985f1b041944c2d94aa2aca615c8b714ce24ca614c5670aa5309e73884108f0f1e1c5574c2580aa00ba611c57b0c45308616b82cf1579307e33784af07191e1e4da8787113d307617e818d04f9225e55889ed1182225a60dc2d504bd03ee07d8af101e510be556897b085d253e4a7895098330d3455843dd8cee2ac21ecc3d907ba2af25c6c361171a19141188cde8d0715c459386cc80b7016c3418aa8982f25ec34c406780ce01ac12f4b8b9cbe18ae5c58e6f0c5528065008ecc80e701cc03c825e80df01bc03a825e982b2a9424e8b490dd12aae3fd8aaa9827008400f8153154a2d9455348cf94c621221eece0d07ba383a1ecce0f07b23832204c8cf08111eb62b887ac982323b46f24c0f955a2ee4328c8dd0ca11eb62ab8b1b0f5a2aa2598cab30b6e2cc42de4be1955207445f04c0d84022b5c0ff46eb8dd62a923f8c7f1185e2bda0e0c1bd03820712071c0e303b9302e12d807104c1302669a8d4a976f1b2455248cd8c5a38bc4a08e3f129e3944466429985322ab2375caad0dd62eda5acc22d04050a664438b5910c50a3e14c828f15791a4614186908a0b17342df40cd89fa03342824c07922e246c0ea4c05955e295c5ad4c0383b200341b7803517e1300601a838c97ff2ab437a8bf897fb0da418e4bfb955a25dc4868b210c9a07522e4c3e30bea1722161c2c915e20b0a5fccaad1232265c3f14b2387662c8c1d846078c0e2a9a4c7c34707c2263a5fbcaa510de2fba5faca730d292c7e556890d163d2fce196839697e30714364802e97df2a944c0866f11112ad6239898115691b5e3d086d697db05bc101452d9aae0b02293cecb1d9a149c29648339a8220cc6a14beb85b207ea366c391163a0e3a121c5670d9908fe11f82431579144e289852f156207744fd8bc297d311b455e47d18f361f440ee4be788e61a625f2cb891d652f8e0df89c497c3164417d485b90b628344244bdf955a193444288dd0b312f7652a8bcc97b72c742114bd98b2223525ebcab10b1613f2290c52113e22ac237dc6fd0df607525eac58911a92f4e2218b2308812b862138ae108412f4619b81dc979f06341394bcd88e2023c2114b5f96be2aba5e5c34f069a2d8e558889916c6225a5e4caaf14aa26a45af4bc590b21acc38949c58ae22f12366c9c500761b325e3c6b50d312d7e44f8b5f10952f1601f81f88d430da43504bc38006077a5e0c0db01c61dda450c8c311412efe04089a0936326c44dc4bbd939e272a5dccbb915592eee0b782e504b52ee63738bb7930222125dac471143d26e646d89b8976711c45cf4bb1879a2af25d7c03b071d2b3655781d5120a2b325d6caad0d6a1f8c5d5c6f5154d2ea64d48a73148d2e9e2118427010e0cb40e24ba5811a108a3f8c7f1154d28a63778a28974703d403780f68ff32aa443e87f8890b121455949a399e633d411e824503b9087e1f0832d1346087a382c7470e092e8619c8aae973f0ce42b3838c973b07e405381fa9737096c054825e97330ccc1ca418582d6061443c4b9787c20d2c4cd4a1390fe284a31cc0a10c71285650a83690aa92e5655286dd09392e4e30b8742969b2abc2b3865a84b301d40378258965705f44cac037038207e2219cab3132a12dc2194995956617342de44338866265257bc12718b12ad61c58b2b07252a5e54b841c9543023c5b385dd152f2cbc20f4a4d8b9a107a466ce6312a239c44aa841111e2)) (q (ReplayFast.packedGroup 6 0x2d605a8bcb136a3aac7358a3b1e063b6446640b5956202d404d8aed088e113c22582ad088a070c2b8860f05b60c4c164847f060605fc411882713c207e441a82f0888b0a742c683010fa902d60e1857106d200142708445165e114422585fb016a183c23782db0bb6308a05ac0b505390c9e372898111ba220a178c0430e250ab60e1857106d2001405ac2d1016a065404e8753085a164c1db429d86d22c9c55e8581076d02d617982d113420a2c05a81dd007a07ea108c581049902c605180b11341050e19c8394826720141f3890d1242012464281e11562068c698814318862bdc4818aa50cc221bc3728d09053a04cc4af8713104e08445538c591a222d940e48c5e853b1e8455342118312383c4908049190a0f9c486881303c22ac40d18d3102862a946fc8d5715ee240c1828d091a262444693892505fe34b469c8b771ac61e541dc89391cd6198443786e51db228ec781819f1cb63c64090811d0c663aec6f281331856257c70287131112386c41088cd04223aac55389ed1396283c5058cc11589050e54f856706720da400284710a9a2a443eb81c5170623542c98753032a21e40b681dd085a050601d839682671b5c553404983462ac40a0857d1a6204cc55881a30afa34c42b381430ea6164c1b480490ab504ce552853d0266246448686610dca310c090829d10be0ab44b0895f02561c4c19386b70b3e0cf438d42ad8dae2a9a14ec80502662484090811d156218cc0cf8e5b0312383c2b3853d06d2355c48c8df90f5e183c30a8d091a32247457b8903060a344c692892505fe198419c8a430fb23c6475d8005154e31643408acf0f422d944b08de5039224c467e89391a22348469d87931ac61e541568753032a207440f859f067a15fc18189a10d220a0c1438281053a33941788b2308d230d23d7ca9f03c2177465882af8fae2e0c2a942ad9db207842ee8a3b1e060f9c2c9855b0fae021c55388c51cd61e846f28c2b1c0a386c4668eab099e096c15782ad171101261b485dd000a34bc16988c70da632a46058691010e10b43eb80491645102646484088afb2ac40d182d30ae234bc00286d303ee014c0e141f78d2207740468262828324341f381a3156211c40478ce3155e11fc69889ed02fe0504425853d05ca346c369803f0afa332418781f70f5e016407986a10cc623ac5678aa69a632abc4f68b5e9a5f05fc0be847e9a5311145768446834b0b642a68b6b151205c464281e1131d06260c481a516c511fe23f8aae86c334245538d29100a2bdc002835319be31646868361154a054c17e89e69a5319144028d0919e633d44568c591719347e6a082931a85347668c86431a423022543c49f0b962a1a0cfc19f034e2d8a68dc2e51631345e2388ce2919b0f9c48c890d1c46391c71988cc9a1f05d40b34d0d900a2a9c62c8b6506c109f6348827c95ef2bdc402c805154d342e6918d351139068e0c081a316c518c62fa86309a0f30ac7024a87955e15a45434d058c2e17342e48b5f113e212c0bf857303860b4c13080530d21340e2fa83e30b9a14e459f85d2887b028421e4d01901e20440ea46a58d921a9267dc49f16610a76216829d164d33e630b8cee99ef05fc4e24cf1893e185c51b47a191ba1e824fbcaaf0bba15a40be8cb10fae1392108cab113ee2d8c0cf821099df070c676c5710aa92dce0e889dc9117187c5b9888a99d705fc0be869a99cf0b4c18a4ce5809a00b41c84ce386722a8266ec6e9093a305402182e903f10f5670683d51c1d336e1ab8d4b1abd33661f081c499af025c1394b2f887a2cbc21f4cd585a60b2a667cccf1085334e176862a94f725ec53d4cd182e2137a53dc6b312650d5e53d83568edf29ec3b7479594f61e52496ca7b12590bfe53d82fe861329ec1844ccf96da20b2665ca49158933260ee84ef06661092663c5e110592a6e2fe89658136110204ec09d013207fa1bfcebb15620fc4761837f12ca3abc5c88eab0cee3b42213c42708460ccc54d4cc5807209145f545c58b8a188a661c61714f1330650d8008997f15a42ab4cbd80c609ca65dc06300ca10f217dc05b0d020bea036c44700da10f22ffc5f10bfe211a65cc2d313b932de29e81e5131d32d62c886369967381c57f4501956624342804cb182fa0b4c043825a995f2acc48c8842995b00fc5b54cab8db221644274ca98bba096a653c5e114ae096a291c5210a460772371c6810dc532962b985670e752df62b881c30aa529e65a88af114f12036679880d19e922763218d4a9127171c31145139562224c5be889c87933b2c76689fd0a2509267068e0f04920f22587ca551751297652e8b0f0c7d328e5568bdf10321bea645c48d19161de2650c47312ee287a64fc00503bd32764098a1299371bf45904c9995622b8c2c48c978146141a64ac28304c1324e0488712992302ac2734c8f8386195a646c5710386195a571cae31561322e558819515c5176621685d897af2ac40c98bd699130a1c1408abc990f01a43494c85902a205c0ea46ad9c1a1ab47074c83885a0eca5f4c47717d132061428089183531fe1f3884298fb2aa417e81d10a2d31ee4d082830e5d2d265528c4d1692270253dcd6d05d235aa182ca7b060a2c5c6744305860a340258bccf319ea338458b8cde93e738941f38e228a273b2c2898ecc8dc71b8c4f94c79920a) (ReplayFast.packedGroup 6 0x35be21683968dab1c1436a86e8952b2a546b74da18cfe1cf2599cb331799138672384e11195366e6cd876e9abf00143aa4ce383820b12529cc43154a33345538c5916ca20121d3c95b03bd0d5e01b839085272acc2fa8f051c8e37e43d88e051272386c5f7893f14a6338c54a83571abe352c6a08d431b420a4c1f18631082a103c1c58ad7007a0e9c2214da39a82350c419829705261e5a6d0cd411a860a5c149842c9b3f0fc47614d9d80861c4a168c2d10599366e6ba879890d337946fc87b110d13666364835a9b2f00cc5524d959c02360a410c6431a950f3e01f88208433338410c8cde85ef0bdc1e74d639ac61e526c9cecb0a463b326c8c8b51265363e1cf8bdd0eee2a92071c05f01c533f667e8c8e87170e2c1c64d8d938610b26c5c3bb173136264e185229b0f1b1467a443d87de10f26c2c09b04fd360e70b8ce29b032acc52d88170e850e6601f8bea87170e641c54d7f863626d21e8c3d1191133961b58ce49afb0eec1c84d7b87760d92297c52f1d992bf612e8afd04bd35e60b78c0c9aef1914691454b8122152a6bac6450ed51f4e27784428147028c13b438787120e1c0fd46298fa618a26b9cdef1c0135c670b8d6f99c638ea6b6c05303b92bee57d8ce29ad7188452347cf8cfe1f3a606c2d3036a30326b4c57b1579359e6798cf5134607bc4004b2b85a62caa6b0c3030e5d357601b81f88e5739345c54443888e110c1a0872a9ab7357c1ab4d5983ba10b41b24d558c8a348c69a4d53807a0f041c84d5198862a945538c5916ca0ea26a7ce51129a13144a78c2712aa2f947618ed10eda2be2194c347065135263a784968b87178c2e1872491270b9c4494b91952a338a56bc39515ae0e4a25cc4b90edd29464aa8be514a22e42297c52f0a620772503cecb140e3b324dbc2e1136d31a671e8e4d0c6a397a3acc759038922460c1842c8ddb0bac23b88928cfb19f463446bf8d7e1bb2184c3090f6222425c4cb89155d21a6434889098632acc52d8c309103350414b8d42908b22044224d4793ce1cba534ca69105929ee0ba88788e2b19ac3a4871488ff11fc5574147863e2aa40ef867f028d0bd617a82cf0591069e5578a67116a069c53d4d458db62a9a69eccdf1a7a2aa254acdf91bca1ec454a4d3f92f61c4a69ecb8f1a791d963b28af8951b21fc1af41a7834e212a22ec20f0fa62a3222cc45d03ba396422c8e5a961f24245874d3d8c8a2ba44024afb9bf237bc7008afa9a6f07bc4b64d33955e22d40d14d2f8c0217d434a4d2b99122682400c801100e077a68dc16f170d345634081d4854735041518d429a271c144ad867f16a72d4c39e4d1182de21e2684c49312652f5e1538bd70939341633981f893f30b4417982c893eb27d44fc8abe99cb00dc01783a307212a362ce862915191d6623d875891f723ec31449f392f6241c4f94b8d8b1a2c9a4f9c6db132e219a327c907132e30f21bfc64f06fd2016684880517190d8e4f9864f06c5232e4f9864f11950df64028d0906f9294e3278a529723193c5c8489193e6224249fc9f3127d18b64f9862c839320140e44309900a342418443a9900a34241d44b8f900a2e3a25cc8051a1212e2093c805024d19166848644923b342448e400b9a12002c68a8d2a8b3b193c2ce46298c9e18a2671c9f31c5933066848d12991f34246884bef93e638ba178cbef05e20e525f7c9870ce61c4a098c6b310b22fbc098871297df21643f58bef0e2931fe114820298bf1b6461bc7050e390bc623982f098032ac43c689ef11152fbe0218bd788e60e325e5c17110f12e260be85cb09bd2dde0c1887895f3193c4808af8969705dc60680ad04c1281e29181ef140d2c0e2f0808f152d271e0c582830e52271c13b4af5807e03ca36bc2bd05821b5c2c485589523023c65349e38a4613fa4e5c5fd17ad24de6848805171e08c43224911853e2af2466c76b0eeb1dd41ab4823807e208a464cab314ae30c2462cb290715209e2408997087d208e0b888218af207e240fc175195120761f3890d08491ebe4058b7f18fd1d4e23e85148e13064c4d046d7895a12ac36446b78af20e2a2e4cab3121a30da2bec17d195108d669d8792846708cc11a824c8a9b279443f884e854f12745a5849085470a9c15181dc89cf34b469c8b7689c7129464744e19c1a0f0c707429b8a361c2414d404980922ab223fc4e71606138a222c19513410d8601e83c10d990c9e01e86a086272f9476140498092340c55942ad815a13ba0d2c4711801068e55789ed10950506562886d17dd04ce2388140816b071c4f14049816a01240d18ab102662abc4f68005105a34120cfc6d303ed06263cc876e826702d402481a3000a20b46828049105a048455889fb023a26d4543407b81420f9403d40b5809220b40d18ab10c2e1724414847e8093068c55883e7124204cc2b88049195a00fc0bf81a508fd01260998ccd05c60c146848d131222248455881890092321469688131aae2464723890d1c660f9c7118a3b1e06383c0cf8e5b03463c64090811d0c663aec5528c430dca2bdc62e8d111a4e0d844928d391a160bfc5bb8d651abe1e541ab83b9187e24dc3168941154e1a046fc8e051c3638bc71f8e511cc602d42408e6b184e104c4aa83271bca37b47008e171c5a0bb431583f11d863b44480859d15ea18a447d8ed90ed9)))) (q (q (ReplayFast.packedGroup 6 0x6246f78e011196360c7828cff0b4e16cc7288b4b129a13144a78c2712aa2f947618ed10eda083c1bd84010c5219c47678ebf1d5e18ac634830919e633d412284ef08850b7e0ea89bb0f021a6a149c25b00c21b02147caa71562265c600895b112908663c6851282632e740ee406d86d22ed45568aa500da04c4373897b110904c630b8131191a070c25a84b71b3104c65568617154a01b44bd88850df2339a036caad05be0a4c2d985ab16762ac42a1849f094a08641ba8571051e204c58781310ae21ddc01f8d8f073601b4216889282630dd455286b310b21b9c4bd82f10e2604c40218129064a0e3433d88e108290a3e30b821905be129425a8b3b096e150c14985b5156219dc7238ccd096a12dc30b85431b322bdc2018d570b6616ac24f8ea916763aec1ba8ed91bca0b8c182800b1bf216042c8858d0f62337c1a98c8f1a4e0f7c4928d3b0f2616746b189391856381470d893f1a5a294c6858d5b1bda38046c18cff1ca22534262843d070625542088e4718d221a42b88ccd08d210142378bd3051e028404d81890d82354401b8d7d134510462088be51d863b443b6820f06f6100431486711d9e3afc7578e6b0c55224e16c8b9c8bcb0dec200443d8ae22b5c1c6839f073610f22dac5930b6a164455445b59b322a944bd86b314ce30046a28aa7132e16d41818daa85272ab41498375176a2a92149c375176a25ec14986e70432216435982df16762ac424f84a506ea15c45e2813105e2010c0948325071a19ec470841594ce237c1cf839b116224cc3c3840507ee124c6944293955a0b7c2a186170bca355c16f8b3b156219dc2a184b7096a129410c8a6706ea3b642b88de50b26185c66682e3060a002c6cc8aa518861acc57b8d45080634346478d2707be249469d87930b3a358c61584151cd634b414945e595520bf46d542939a6a127c7548b3b1d7615c41494415954e2a944bd8c01132e16d418182c905d21c4c021838d082a32722daca2d1a26124c6c881de87bf348c52942df8c2e0dd45be421987be0b7c2d585b306ea150c10c85710b4e363c16985711aa62d2c221807303ba10b41a08391087b10f401b86c0843308641ba8aa7155a1bd44cb864f0d32328455242df86ea185c16f44e187c616d2219c643199a0b8c1828d191a4a34b469c8d4d19d21e5468e8c8f06a6049c62c42df8ae2354c2c685811b6e138456b838d11260b7c5c680370bca10ca270cdaf077636dc5cc43df8c2e0dd45be4219999a0b8c182800b1a32349449283751db215c46f285930c2e355c673821903860b4c5a18b7d0b3a33a45588ebb094a12d425b849f18b219dc3648ea9024e2a945298aad1cd60d4c6478d21104234ec3c987951ab630ac6f68e07196624d449f84e119ce1b740e18dab06060b4c5538ab10ae2265c5168b51155230044ad889507be36c2270c4e10b4e2d2c69686430ed606243b98c7089c3379466682e3060a3464692821919d231640938353191e348469d879310421e54615800b124a355c2ce8d5b1bda381c49a8cb3127e2ac433b8ebb1e0a34b4321876b03121dcc2704c719c8e0dd43d88d531b06116467f89411ca2253c7318955184e2f947618ed10eda083c1bd84010c5219c47678ebf1d5e18ac4348c6887bf00f41ef839098df2a9c5588c01132e222c6898a2d13691d56638875518dd372e3bd81de967b2cf42db4dc9824e0d4a6e3ce051b8b386c6604b4f836a2d3a6e1c5cd011e097a6e0cc7102aa31ba10cccdf043206d46d54dbf814a114c5e94429955a2c3c65188db118610a2051cdbf0d22028c0ee4dbf81d20d0421f4d4f99fe353a410cd191a421da44104d8785ca09544e243d79ca6398a120ccf3048233d21e8cc8907ae0f42488cd411a860aa44884d659b0e33ca635c6c9154e193c552442788e2109a601cc6b15492fbe4c08aac925b00440078c02877324b41dc42ff85fe0ee2498c92d1261167617f8930874b16741d2437b8b3a0dea49fcbef127d33fe5f78e4099832fbc71f435186a23302182c30519811e566b28794991f33fc64746d58daa2a92368c2e90da1170e2e18ab28e2b1c5455249cb93962ac23d7c7af1565340e6818ab2993b18c455946e38f561b8a551c6f519391e1e08f87868853044421448df86ea237a25dc4a5097527ce4f98aac8c9f193c55642a7854e2a92445c88b15612a1e5438aae8a831504558497d80b60c0c28d476f92fa2aa2342c05b15461a1219fc34f067d0ea61d4876e9abf020c12d49f598e231bc6af8152931327d476648cf9312233a53bcab11116226453b8756997306d465c42f185e22a926dec08d017536ee43288550c4d14be2978eca9b73092c13d4a7584e601ac13d484594ea21126dbc46f0b9a105c2348c8915f90bc617883909b6b352c3ba4d0b9a5a342a1e8c3d10d21225624989b5112a077a6d9c599161d36c660081df000a36ba689caa7023a344a5e2cbc5154936be36985cd18c536b62fa8d469b570b4c1644d09916e30046844b53954e1c145a9870694a3309c3cccebb15622abc754867714a11916322876887530ea43218798987730ec5524da98d02196222ecebf1da23b3c3b6867108b9225646088b51129369e02081f895a30aec13941fd83fe2b440fe4da5814a1cfa183c307191d317662e8c8e90472a9401f80f705b106f616c81bd1045) (q (ReplayFast.packedGroup 6 0x2d7c4e182f7116216640f081c501422874139828705061a44185842d11c6219c3bb49338b222c6a21ac933167e10d2471c3bb11c524ce2c88892919f18b44a046ed941e233a305c561077e1dda1e5c60b0dd90aa60c381dc85471a441e58c88844f06e44b68226853f35046a182a905460a7c1e58bb08e772abc3c289ef0e75238e1a083b68f27398c7288df91b8d179e0ca8512819f299c06744cb955e26d44268d330bcd131e59386ff0729020e1b48083154d0dde55988130a01033e5578a1118e9020e04184a511c62acc2c88aad121a30c417e80cf098e132c19a8376819f279c5568ab3121a0cec5578a5516be20b430086bf092a1cbc537893300b6033a1bbc2fd13ce164435f83770e5e07741df83bd0bf617ac6108c0a892b2ac41a681931b1213fa1bbc5910d7e2c8c34881dd00aa097403f87d6841717ec3a94083954e2ab44718ab3121a0be419d859101062a9461e87930d7e1a441bb849505fa26841058bd886ef164459183770ab52b5e6978a1c92f32acc40986ad94b619ea24acaaf0d5a2f22041c8e31566164456b88130d7e2c3c02a84951a1e0cd419781c50d22020c3dc82d4892b2c3c02d859111c62acc55686bf121a0be419d8aaf17921d7c6978a6f1666033e4f489eb155a1bd406180cf0f262f1c24a897910f62d2e28d813711952cce3488a1d013607744f382fc961f16444718ab315ae1afc40982f912662c8c34883bf077a2c3c17e89b78d22279c0ee872f011217ec2f589b70f712c3e5598aad121a2abc6978a1d013610b44f382fc95af2ab44718ab3121a0be433d8a3f0bc2296c557833505aa164434f86bf11db1a4447681dc94ff09bc1304a519a1e071251cc85f18a907360e681c500aa145a500c0e114010ec602783b08a3f052c0a8c15103b9146628f85191579280606184fe93e72acc4848bf485c32af464482e104bd0a2e1458b26854b06e465f41d3955a265c37a87e2839b074c0e642a1854a0a840ee427f830e09fa4ddc23119f926e65058abe927b3b643b6493b94023b2a499c0c3019e0eca476c08918c117b62f68abc91c7238c59f83690b22224a471c3690b222c6a21ac3690b222c6a218c43508620eb2470c05b1645237e2fa8538919727a44f58d7e914f17b43a9489580b61ce2449c1b919d9219e23c86fe900302845e947cf85d2217c07a47938186033c35a47599a4230246ad46ed8ada1bb22bbc40319fa15dc64746df8962228234fc2830d3d1b5639786bf809e0f0459146ad954a1b9c42f89bf0e2a26d20e6c1cd03891a7e0bd8664895f0154257467b90162e043a146759a961e522decc2b1b8d16de552866d0e9222222dace1b127d13ce2b4842985a610a2229c617189e2aca21ec2e5138910a60be81fe882b09240f786ac882315a40be8b6a86af0dac1ab43eb9bf21ec46ca43a58ad205f42ee84e886bb0e941ae43e980da2abc24f856917110dee05a855280db01b455642f18236344a138ca0913d2212a036c59100d9059e0b78166834f2aa443f8da880db185c0368aa9034e16241788a67156225dc45b8411156209c41ef8ce7154e1be45fc427184e212d425b854318a62a9c2dc837a84e317342db83e907d602d42e685b707d216f413885b906f62a9a138c35f18a609c468844118bea340c14983e3096a12dc2a18c53154e16e437a8bfb0d56229c200cdbf12650dee4bb86bf132e194433a42f1834e0b942c48ab1155201b44bb85930c2e10046818a551352023c2e6857d052631cc2a1853302fe319c55386f510fe2f7c3268b21148e274418482f10d3e1b04019837a880b30fc702440185ca339c1af81c3018e0314360875902de3444047826704c50f7e4bb842886f70b94554830f03f6319c24188010f9e26d2192c627157e282442e430993ca29fa178c1e31abe27940ea817f0ef109660df8d10843326ec4dc81d4834f2a940d3806d04322ee211ec1bf1a35086655281a70dce2aa403689770b26237446d8589156208f45e68b330b722f140ea866d114e029410c83e30bea2f4a11ec06d0b122ac446d88dd154a069c3738aa912ee22dc2c98617154e0a4c252849f0a8614cc11e8a551a0508f611e89331472173468483e308a617d42dd8bd317be16c4052899913262b4c36f834f03aa09642a642199562124c49d893d043109663c78dbb0c3d08f65548aa710fe2ac446d88dd01221ac435489e503aa1e3c27987f30cfe26d4633817f05a608f40ff80530d8a13bc2e6809b050a096405d42938b9a0f8c32a428f85a6096a122c94f14a1069e596861716fa2d0c558849f094a3b640368977116e164c1228a670f0e0a3c55286b314ce25dc45b88db11d623b40d3869b0f021b54553428f914a2a9a122cccd05c60c140058cdf19d2310c57b8353191e349c4928d5707be34ec3c98d6305fe37e43d88939156219dc24f8ea91d7639ac0e18aa512ee346467382d30df22a9c62c8a5316ca20846ad8c3f1c0a386c49f8245199a0b8c182800b19be33a457b8353191e349c4928d5707be34ec3c98d6305fe1ec449c8ce714a620846ad8c3f1c0a386c49f8aa7038636ac18186f905a634645588677093e3aa475d84a50ae22a945548977116e23ac47188ed189a0a3c72386431a5a1dac0c48def1c02232c7828a550b4e33ac4ca8292848b219c4f984811c8e17d43218d2d0ed6) (ReplayFast.packedGroup 6 0x641f384ef17a50f7e01b8b9c87a72a9c36d89970c0d0c4625b84b50c2e1a94556890d1bba326c25b84b50d9218e46898aad121a127c5578a5512ee0f4c2548ab107be22dc2d384b7096a16ac2d981c5016a0c440e28033016a309455485b9091a023c14743118df607543f1848100620b646ef86ab08020c426efc08f173613bc2214ddd822e04544998aa69a272ab44bb890d06ea22945534a1983aa1a0450c4b158ca22ab238ccced0e310d461a88cf3060a0b8c6668b1519e9263655284711319034655286dd01a1131e1b484c6864b0c94557422184422aa20e6c1cd15510f7e48683de85bf0b7c5574bd797ae2a925e2c0111789308600b8c20823b046c08e493392662ab236fc1150dbd31566898aae936f315455449ab90be26da450c9ab1141376e36c8ad689c313845594dd989c22aca138c271155d211650d884496f72acc4238b7b0e8529165228ab2891b1ea42464d0f8946343a376c8750dd932fe65f8bf48aef15dc62e4dd7811a108261ccc391565375600e80191345374e011801f134537462fe843e9b9f00fc4b34dcd866611346244a3d924628f2632c5e114ae023c5dd4b338a7a2cca55bc5fb0bd63192272c4e5156e07fa6b5c7171ad5371e39082a6809b0edc02683ac9b7f26d40ef88c116c5196e557817d0af2196a6dbcaaf1352295c4de4db18ace156a424ca0f149e212233dc567055d18f6559867b0e862ac4252863c9b5f26a461c4ccb92062fd465f8ce919be16444494a63949e332a52fca5f14c62afa24ac49515652f3e17e8bce9b5719ec5594da986ea3342424c8751091366625286c1156632143a14d958672191a6c8c571007e11c43508369173a2ed419680b4961f2a940288b0e9b1f05fc3c0826096132abc2ee8aaf066214423b2cecf1e061d92281cab10a0e2c242814d898ade311a6bfc08704b506ce1418229036535f624c81dd0a1e0cdc1d2471985a60d8463146f1954e1a043788718974b204c52b8846956f014c55b496b867225aa268c04f09a1079e0f481e701e90976046825c8cdb17542338ba4855315c436642218442088c02782a8893b2164444849d0cda1abc4da4d5f88a2108a6a9c6f90dce1a226a8c5710731352e24087e286b317741ac4d3b920a2aca5d8ca551761346e1f3890d189130be61781c4807711c401d8cc89a271e2452b884c8287159c0a14afd811a2bf2688c6351cc513663bf84d89a170f8419684249a1317842e6884699db0b4c3694ceb89021ad456e83b499a315cc2a94cbf99fa1f6462e4cb38386154a64bc4b5096e366227ecc9709f932be2e68b9a914322bc4504ca38f4214340ea4ca1954a26045644c9988e60e541cb898101b22a92648c9a9155d31fe558834d1931123640c848c9477061c11180ad13411c46199839684ff0a0c13f43db921a0cdc38843d39476328a1e8c283050a0f441e983db03b931d6043842098e3243461e43278ae2006400d832698d30f14644428f82fe0a3a630c44d06822b4a03cc789166d01c6038807898bf262c2134c558452315258dc59106d22c6a62ac1870445254e554895309dd314e557856919a22aba152c59105492ea652b8ba892a7061c4a94ba992322ea2627c58b16351996172869111da05dc3324511955e05f4288415d921a05745594c318c2e2df2610c52906513026552808b08d6052c0794bdb838a14a45e2c1cf184910865ed842080f301e45ed8bc497eb240c5548ce119d226ea57acaa505b22bd25e6c19504e52f2655286b312f612725e2c07900e210824e5c05b06391f060bf82e900821f040fc434b95620d2c25589ca95f33b443b68af897632acc4868742971b19bc50887cc95e720443a0471b814a1c6a56fc5630aa9160e2c18554823b04743368c5e931326247654a518fae29421d7c3af165a0ed243bc08710ed26de174817d03f125e61f388a486b7204c1ad48b5956629cc657471187ce1134570460b89de2b82257c2e515bd0a1e2b88af280ff0da403f40cf819e2aba03fc8b500fe0a1c252837715590a1e45a8ab300fe0be44bc890d1559020e55289870cde1c4203fcaa7155a22d4559890d050e16445c684a5167201fc0418b8d094a22d455686f5156624342c889770fc62f7c24082fd046e1b52041cb8d050e2ce404187770c1626da03fcaa512f62f7417e88e30d7e1a440e889e70daa0774300882d0bc2155415982c104be024403f856b095e1f5a5c6c59116352cce2cc8236936f0f041de83bb05fa26da36ac9e711c61b52304c1930c111ac6358871c961f1a7c4764ad790fe1c9a46fc911078a0a7a0aec15d121a237a499c9770ca2229245ac287093e06e45ec48679922137a21ac3bb16450a1e5578287086a2acc52a859110ce1294556890d105a2f7430086bf11c61a4450e809b03ba279c17e48b1955e22d46984867850e2abc21a8ab30b222ab44868bdd0d7e238c17c886713ce0bf2143c287154d12562cc8742850f2a945578435156629542c88933094a2ab437a890d0e8620b440c881b0c022fec35f828711620d0424a8866916310d45578aa5126612945568ab314aa24343a1882d0c02206c37a881917f60a1c04185910d7e125443383bb19422f1a433c69103ba026c56b4495954a06e42b8803f05ca05dc63f42878b221afc2528aaf086a2acc52a8083156212540c984ad0956))) (q (q (ReplayFast.packedGroup 6 0x10ec25a84b70d922a941788a2d136a2d8c46081df0f1a31b4677443b955a24645538997187209ec13985e10ece0a0c052842d0e72016c21b843b076920865598f05096a12dc3648c6b154a310c7198aa718b22d9469e88210f2a30ac6fc87b1127238144458c59154e2d9469e8d191089222e3168e1b1bda330465a4885954e2ab437b899717fe074c559891b096a12dc5a98bb6908b34b432188cc9023246461c85e10ae233b4408406b857213d427d84f909ee12b42558729197a09ec139848f038a01ac0148c8290231c641bf8b988c27252439f45c190962d8442e429b9bda32520b0c88316f22212096c12d10262acc407883f10760b0415e82b90dee0ac425b84b50d922ab45538aa5132e15c414d86f7025a20ec41f880f1022204c55984b7096a1b2455282b9094a12a45568aa7132e28b45588265155e0bc44da8845057a0ac42b8836919f2164c4458c01032a05840ef8473130225d44c188c116c629dc3008a6d0de21cfc5e68cbd04f634043a586c100d622ac68f8e0885372aa45f084730b8a37744318c070536016c1b485910b5208ac5918c9d0c2617045934ddd86ea164467c4be191060dd42c88cee96a72ab44c08dfe907b164450a412d825a2a9406380c5107a2ab2511c09300561b2405e838c907b1b0432e412d894a099416082b90dee21641b48aad0cba12a45538a29144604b448b854d15521644677412d954e28a409687a91552164467c412d954e265c431812d107a2ac455781d5118633bc5538997145a2ac42c9859115520bc463789b50fba29dc39c4a23954e0da41608cab10fe2aa42c88cee8cbb129455988b5123238320b0c4b7096a1b2442c86f7154e288c2548ab1032a12941328aaf05820af415c8be100b600a43608cbd0c02197444c88c102c221fc55485911c4d05865a981610b22224a5f0c4b7096a1b2442c86f7154e288c2548ab1094a099455782b91c522a9c55888c3118207545f0887f18023772714ce29136a38845f04e29954e265c25484a505721bdc44c8601197a1b040f08c070d31389e2b885548cbb2a9c4cb89ef13da26d438288890cba301c34c4e2190fe0bc26eec68116a5347e557878913bd017e02f86cc996b091464ac3eb1c7509967108265093e2aca1bfc3bb0782318a132c2650dee0dfc062806500c22a945568aa71232265c327869908e636521bfcaa704ca2ab448c8e210dee265c62581d30d320dd423987d7004e2e7a132c2651c420ac41bf8061196a204c64a4cb5893e2aca1bfce21093e0dfa64ac17d19512bce69e88cc899f1324267825a906705f4029437f84ca2acc4098d19123a34b43218929103620647818e471c420b0415e86f705622ab473587f112060c146928d391a9a2a9c62c8ed90942126425187d70d9200ac0f08027154a310c31b853d16ca1e9c0e48df91bca32fc3d885911262347449c8d3d0f2a1dac61587751c0a37b457f83eb127e33fc728894d098a309c209837f0c560bb46ee89688b4705ec64a40bf8c02168a015c0bf005607121e7c17d079d1e5e68f87971065099615e82c11c42128425186c9154e2a942ee82651bb632d45544429954a2bcc60742659c422ab459c849f094a0af41588d5d085205f4032806100a6099412d80ad06ee371e277842095e72a9442c8aad12461a9c5798dc70fc538861b48e209c4b1abc1534c99811e207a389c6f7056220dc40988d718a2024464c871294ff29ec0ba8a7e9c4711c401f8968844308cc11044678ba2119c20e4395872a11cc7114bd795122f5a711c39100861ddc4444a298d4e28a2710c2bd058230a270fc28d017538665ee86d496b300f45ac4e178cc2010c0fc44e59816139270ac08f103e263a5bbc87b064105b60b68b76926f33845548aa518862d9449b4e138ae20da41b04d5f8116357a62fcc5f03f52e862f08a5717422a5a708c33b06722abc4da89a9113d383e45a8ab09c1b26bc5584cb586d232d257ccec312ae2be2705c333072528fe4868a3e8c9312944d486489c1300dc1ef87d103f535762b887d702fa3572701caad159637fe32888829b1311d46c44dfd9552262c1114b5590fe2a9a197c32f065126b60ea817f02fa0c244d68aae944f071c1b78ac092df0b4c4b74083954a289c43786b316aa020a56ecab313522322333c10d0ca2199a302ca1b0c09229e554867f0ff61222112c0c7006a2f12111caa904462b7411246138c26229a311c91916d90b7616e8622873306d41cc4dfb868a11342204df7837210f25bdcb7b156537d648288c89be7301c4504df19aa62ab2657c08f195d37ae1f1874296f7241452b8b7a9bd3284403c4de785a60b326f1c1c50fae2f2a6f0caad0dea2a9a6efc571007e1e6a6eec4170af93746340829a9a23029413b4b25964a0772122cea91ca6253468882449b7b05fc548407980f22aba5b6ca7318722db442147a5811e096c54885cd1059199e3d286669a27026c6de4c9b8e5e027463d4b3d95662cf439240e5988a03946214b319566127c30b8b3098f30b4c1664c25895a154258cc117022605fc0be8c79155d2c36554858b16192a26021849093230dbc4c848d38a7a2aca2f6c2e51511178e2f185ec8e8317d42214047808e0712351c6a30d721d0237dcab1069a234a355c02100321cc2352c2d5163109762ee825c8c730d346e84401803e) (ReplayFast.packedGroup 6 0x7f6116803d0e1d06765368aa48337346432184b882770314364848f065a287a078c2c119050376359871c81a313bc4b28cc8805700ac1608ab106d22d0a015c57101a22db45538c9505820af415880dd01e211c4015809306d215542c0858d011e305c1318d8b054604ea015c0d116da031406e84710d9200ac05e8a1e82772ebc3484139818a0af46e786c9005602f45da40f1818e03143608ab3155a2a8c6568471007e288a06ec0d1155a031c5b680c50d822acc5538c950c0a21fc2528265155e0af437b89b10fc6248c4f280e301ba16e44098e0303aa0c84260897312fe24dc3e0885111e60c9206ec0d1018e2db406286c115662ab437b87e3011e32541328aaf1362248c4f286d7154e0b0415e82b9056203c401c80dd008224dc2cc853d03ca1e3c58c86c903fa098c05e82ac81e32794553887f094a1bdc1878967091a00ac0ea8b150aaa1a0432f85930b221c1c32c40e38f42166426c853c81a31bdc15c82c104ca2db42528c95155e2a9406884a9154e21fc4ad8ed901c626d409c8b63155a066c2c9861f0e0e1f740ce80f10e1604ea0cecb630c0213820cdcc6b01a104ee51a832082732d8c3008aa710fe181c28d80a500b62f3430f85930c020da459183c107761a4a078ca330b61038e5528aa710fe01ac1328ea9155e0b0415e82b90dee0ac40f78747026a181c5f080a50bea065413c809f01c621644558b95151211cc1b487390a661a82071caa5154e1d1c303813b1cb61ae42fa80a510fe04dc340805b026a07bc55684a91d76310c33b8e4701e226043f382a702721ba441b81170ce60f8c44189ad040207e45e983750a66038c591413996a62a92078cc59024e240c182800b154e2d940e48cbf1a4e24942738d2d1a3a1e541dc8d190272350c7358de506d21ce4078859115e60a6a078ce3316ee1382068c6f7057209945578b6d192a2a94553887f12b612941588ab301e2034418b819b0c023164093890318862a9c5528b65039232fc1828d270dee09945578b6d094a325443f895b01e203442738d2d1d762acc3028f03057237e400589251db219dc0358e471d522ab473584f5180e38cc31a819d0cf2187c3d8878f0e0e1f943408d3d0a7a348c3f188c91a6a379468c8362833b01ac37b8aa515662ab460386351c6609945578b6d154e325443f895b01e2034475d86051e060ae46fc8ed91c8e3aa4303851b014a1d5c66b827304f2180c04f89b5051207bc09a8249002a06643ed819d1cd62ab462c81271206310c5538aa516ca072465f83051a4e139c00589250cee20dc42a88590766288468c8d2311061ba43b48c1106c5067644d8a211729066e44c851313da26d43c787070e0a07bc34086070be2066c559881314ae12ca0cdcaad0a7a26c41b48be7112d034e04e8d6c81a3164c1608c46802b06740cd80d3097a12ec00a801101a113d65568865130616c4491892114621532078cb6d155a0ae464a82c109ea13dc3a984ad09f613e455382bd04e632f44d0871b0056272c2aa830d08f203c42b78c88992b0b04641cc5b15510276054809d134104fe09f8db698e31784047841e98db188455f8a49148d100604d840098d70da467c4c5b8b220da44494c4786d233ba60bc46f188d301e556890d182d2f862fa82731b492d2e5a58aa6976f0d843e94b99866635625bcc4ef066635ea5bbcc71155923866e68d468f1b11f455e473983de04dc21688e08e0f04dc39c89b50eae18045b145f18f1e256c55387570c022d8c4f689b50e0e1ae468a45058be2141218bc9ef0f1a180a0d1caaf135222cc18b81a302fe329a5b6c2c119192d863ba829a967721445bb499b868e266a56bc6010bea211a111c1870452088a53bc28513410ab6156881c94db36dc3a388aa80d701ac1608c8c926f2374567491b807a08b40fd40a9815202b40ff48cd96da2aca14dcdf9187e381449a8aff0c5a3304728894d129e25547318c2717ca3b0c768876d041e179431486711d9e3afc757862b1cbe0a6c72648ab90b2389244bc6d30ae20c9c6c581dc9117265c556488595521e340d348458bb6308a410cd8b0e3120466008aa88ecf07543288df28877327c13e406b85820da4035859111250ece62c8aa7126e2b5c5294343885a0d0c1d94437932a1b02122c023003e05dc4b68c0c80e301cc0468071017504b61dd8e0a80d701ac55882c1057a0ae41a685fd16760da43a985550ac215b439486ab085a0edc21b847919121192072cdf9049224e2035caa901ca07940358265155e129437b8aad025a12d43648aa5154e21fc4cb82f1145a340c3c78a73091a225c6e5412d9566206445a40e5910a04b468c8cdf06a234943f8890319d232fc2738e6b00d63b6448e892504ca0b046f28931104204b468c891d19be0d446928925155a1fc44818ce9197e139c6f289311cd601ac76c8aa9094a099455782c10dee0ac448c836901ca1bdc1b48aad123201ac554812d094a099455782c10562065404b8aa710fe265c34c8473102212d43648aa518de164c67740e5887616ac78189f3187238cc69685e10c86204468e8df901ca2f9c23887950f6224e44cb8aa5185618b462d8e051c3633041228e3b07d637b43ba876b1a7a15c467787190b260014600876088772aa437b836914e62ab4035812d094a099455782c105720ac4553887f132e)) (q (ReplayFast.packedGroup 6 0x2ab4490812b115e19444d88a110dd603246078aa4825710342c88b2d05821fc46658aa90af614cc76c826500be0054240806b05620ae4709812b154e2a8c676412b8c6a379466f83510016349c49284e7126224843d88d2d155e2ac47548e4709de165c7818add1a3a167c3ca8c2b1cd613d40958d2f07ee362c397412b9c6618b44a0894f0f321e4c61340c980f60c94064812b0d82273c41a457b8f6210342c88cdf06a2002c2998b2d1db20994557805f15623aa400a848100d6391c15e82b105720b0404e85ad154e15ec4898115022e24ca2bdc265155e2954489857b081a14cc15e806b05720ac404e8b2d00be2ac400a848106c21f4c2d983fd07ee2b7441045ad9c6618d455687f11242317469384e7124a16b44908001022a045c15885c101262f8c6078aa48b831b246078aa48b5b37941b0893109de165c7818add086630ac27a862d128239ac4a78799184e398c7288cc11c3637e4702459f89de1f4c694857b0682178463145978b661d022bdc4a50c0216ac522456f94762aa22a9c3690d7d154655387a11b4e2b3a078c0f1154d146629e849481e3099455788b7109634cc00a86f70d922ab455280f1132626646dd45138c7a140e491854c89ef024c0e243ff87fe0ff412d440d85820da4677415f889a13bc63d869101320984206826281e32a945578987116e27042db815f03bd017e02f82bd05820da42c4855080bf03c4035834d002a120427b8cbb00bd03c61b4858901e20af4160855089f301340ee42db85b618342bd85c489eb24d46fc8e0489170cac245435395ee0d4a25ec5710aad122e011801d0c15111655788b313da0eca21dc89d1ab50ed66748cfc87671704557436f849a2b8204ac44501290cfe047825f1b86331a19ec9a911690c5e2ee869e834b0dbc0d2430994ae17f455889a915ad0ab630083e70b5a1eba124c023003a2de211ccabd0a7627c428c8ab0835729cc4848a46835334fc55241a1954a1c14312419985e60c0455e418190622aba0b9c471028905962c98cee82732ac42c48502826f1fec34b41359a723532078c06b15620054240834d0bfa32ec02fc4ad18661fb4014831c80570da41da4015802a0b0455985f51bb10056015805f1032092402f881b04ca2abc0358015154a1b5c55889a901e22a9c43f802b05820af437b82b10b321bc4340851b026e0cf436186c709161a3409a8ab1135228c45158049067d04d63f188630d3206a419f8181034204ac2b981ab1b52263409c8a551161017e015816502e61bdc5568015154a0994557802b01e22a9c03586d71562017c09a847110fe1e7c190886109b218144d482b11246243429e86f10d0204dc5a58199030222ec45e859f067906665af812b0bc21f1c18b83751431059637b8aad002a2a941328aaf005603c455386d71562017c238887f0f3e18144d480c5018e0b04431869902ca273c42186c10525059655383690642214c4308265155e1b5c55889a9018a031c1a782bd056205941b48265155e1b5c55889a9018a031c16082bd141636a463686c112e236ac2f0831682cb04ac19d8145148e1d0c42689d513b21b040bf87bd055a1fca0a2ca55160504d655687e302e6038a095caaf10ba36f4425405f802a2a9436b8ab1018a031c5568265155e0b0415e82b108e227146a8803f0ae20da464680a70d82024c51f86c9018202f45f98c030859005615886f705720af41608265005603c45578aa7155a15c400a817f00be0dd40b2812b03c6043440d89231bb61f8c5f3809d132a014c09a8a571b32154a09acd8b03ed04ae2b88375154e21fc55689e502560dd40bf8571154e21fc4ad88190f021dec3bf854d047227140298691000a1c140ef813519ba11cc5ba84f882572d4c0ea8b4319de04ac55885930b22384c0a287450912069c00287bf032a027453b81dc80bf2a9c43f8aad0ca6218c441817308e626044f285130a7a16643c083690a9a13e411c40158dee0ae41328aaf005603c4553887f155a15bc37b82b9058200ac0788aa710fe256c1ba8165002a20fc40d88190b322d4c378812b168633bc05281371562164c2c88e13034e22140ca843a802b0af41608265155e15c41ba84bd0056059415886f7057201ac0788d2d154e21fc4ad8aad180e18d471987f112060c140058e6b069e391c7548ddb18ba027469384e7124a00541f3892312be153442c8d191a3a190c3ca83b900be380c5a1848d1561017e6f2805f140e13bc0cc85fd15ae3aec57783b30ed63b645b04199954e248c1f38ddb013a13bc64d8441000a029430386f10e0a14f43c58308802b0af4160857106ea12f401581650dee0ae40788aa710fe1f8c34c8be7046e13d42cb81e3154e03c46ed857105620ae415e82c104ca02943ab827304f232cc5a18cef050a335c09c82151c12066436080148b2f17e445f456f8ca6218c441817313ca144c29e8599091a2ac42fe890509e9144e6e88aa680bf15c401e805f0e1d13e642c8285112d13d6553887f0a9a165c38587570a361a0418444bd894a154a11cc17f0472363a25cc479089634a2210cbd3017e108a1b1c3e707c61eba192c265155e0ac4364809315210c5e1328aaf05820af4158808f152e0cec1968b5f0d922a440bf809319a22172156c98508f630ba14dc6c105250926088816518ad08061f185cd0841) (ReplayFast.packedGroup 6 0x1a34323805f0c76240c182800b0ca62fd43448d2d0d26204c68c86431a4a24a40864693999a376c553468d827e2aca33cc2611a4e249427389308ce334b400586431251197e18286598016349c49246538016349c49284e71261191e31d8903060a002c6ab859d0c8634b4494464187c2266a31dc12718b10e261c48de48c5724345564629955a260437381608c4b1e3c31d452f83de14ba30fc08f1775163e55386f5155914562c785148c3b02d46f1460d95521fcc5aa454f954a00fc23880f48113008400c82d50d2202243dc4117822e153c36f4131866615c4098460b90822f7a302caaf14ae26a46db81df16de1e1a301caa50cde04f22fcccf319ea375450388070be308c455445e7850a114468945c9811e32a22e2c3c7076d17066778571144e00dc1d186cc88ef173430b84a90b7d0bbe23b82ef184516b6238896a8b571ea4655459f85a61c3a2cbc1c5006e2f6a2bdc0870c8d1546557877f16be22bc0ea4271955e29541384539954a023c23882d50ee114ce3248bb088af12a430b84568a331f5c517451395660ddc5c085c88a0b206443f8a3889ef2ac46198ae689b3023c367449d958e1ba2245c56706d232b401f81791add11665578a110e75115e1f1850488670da452e440d9bf21ec449c43f78ad205f412d809119b90fd61238456875b2f9457c437d8b022b7a1b8c1c50fda00cc5e24325878e31a2176c2a5155d0af633f869685632374371427d868e09f2147c1c3058909f61b883ac84c32aa466f87d90769088e2738d6283ff2aa40da822283432a9437381a8833b21646cb417385a6338a0afc725167e14e209fcc5b167e2c6a095c9230d4502a60bb80a904c1043669c8d4d126103c600c802118c5017e160805f191900b6016804b03f5034e160805f15520da44ff40c989de375c0ee40959a7a1daa032c6bf1991017e6818aad081a0af415882b900be01942c88aa9012a2a8c55340958506268404c8ae480cb14cc04e405f81e2384c035809501e210342c9805f04ca2abc00a848105620ae4596853309de2ac40328601055a04fa032c4ef0256165c5db872f00ca0f9c6c583bb066636ac1fa835709ee329a04ac0f101920054240806b057a0ac415c88130b320da40f080950ae2027408680d30c020d840af8bb70e5e04ac0328d8b038a0fd41f988d6821b02742d585b3176d034e0358015057a0994557805f01e210342c98369012a15c415c82b1013a043455280c90b320784252848106c213bc095813f00ca0f9c0e28a45012e024c2f08a7703fe385c389833301a504fe2218d2915da0d3c1a085e704f904ae1a380c11a51043601f8dcf0d9202f4238838c812b03c46f28d2d0fe2240c182800b1026190c4948d191a4a34e46a68931019216640f08265155e10342c9883f06d220ec3d884a500be2ac433b8ebb1d5201ac723801505720b042c885331db2332c554831f1a3a1e5461584f5021a03147358aa718b21b044c989990d02069c7818df9012a1fe470282850506386c4fa842d127e1ddc6a7833b017a2e44192877516be1dac4e8862706fa20d4424410d907e2ac441d831f1552099455784a5106e00545528661154e26643408acf0fde25743fe88490c3a06843208a63009103c6064840d155a164455480f1021a16643d08aa6821b103413280f100be2ac4158810d01e210341328aaf155a12942c88aa900be2ac426c80c9018e031455386c10f42146419280bd02e504360958aa681e310341328aaf155a12942c88aa90b2614cc59680c900be2ac400a848100d60af415882b905821bdc04e80f1018e031455386c110fe06740868a570b720c2446485130a320f9c41c86810fa633143f7410d955a12941328aaf081a164c07880c7018a1b0406485910a6606745d882bd00d60ae4158809d1552017c55880150902023c09f8aad094a10342c980f1018e031436080c90b2214cc0ce82b1011e1b3c1608d890b021634035810d124612542e7832505c20d1c06084b8827f279409f810f03ca12343c78b19051e1b2402980bf01821f4a09fcaa9154e21fc15e82b1057227940ea8651027d06765548aa710fe0af415882b90dee206c40c883f0b3219445fd813f8d02069c2a887ef032a024c66289a10d92093c34880c1091503c65538aad154a26042068265155e12942c88aa90a66032402f8ab1057a0ac400a86f7132626640788a571026328409f8859033a216c504854d0e96248c6b540f18fe210342c88cdf120633a465f8d2d1a32347432180f10eea1dac52940f198b22ab43f88903060a002c2068265155e12942c88cdf19d232fc693892509ce0af41608433077230fc27a80151bf2381457f893f1cd62a945b28c430a6601ac15c82b1013a333476c80c91a5a017c55886771d763aa472386f707ee16ac2d984b7096a03c42408dd50fa503c60cd8afb19fe39444a684c5129e309c4aa8be51d863b443b6820f0bca18a43388ecf1d7e3abc31582ed14aa2c7c47580f087ef39ac5578ab10cee3aec7548f031a9e2bec0cd8dd508b225044a78799184e398c7288cc11c6629544868b21092906765528aaf1592067424e8b6f154a2abc52b8859113e22240bf8d0482572a942c98aaf142219bc2c88aa917de21fc3cf87e70ad60c7c3828091034503260008115022e129402f8ab104ca2abc15880150af6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c55681cf0c2e2acc409800f001a1bd454f805f12462484157800f001a017c1b881e10a7a248449188130dea2a8c2a6848d033a05fc2b48b6a86e30dc455442af954a21642a685971551073e1b4805f039e0abc00981d70a310abe3cb898e839f170415784b110262ab402f81cf154a1b9c31b8a13154d17062b48b2a839f004400681cf15522a8c55342af855e17b455242af86d22a9c54f805f0f2e18dc2ee8aad096217042b387990a0a14f40f082ae8b8312c402f8a9f0f2e18dc2ee87990a0a376c40d867b181e1702279caad1242248c4f28a9f00be1e5c5c185dd0dce1e4c4c082b1196e166429e8ddb0a9a1e3c27984af05d218341fb80f10e8e1b123ccc56717062cac463861d04ce379a31bca9f00be1e5c5c18aa90b2218da3cbc0a107ca21da14ac09b0bd60a5413c439187760cd41c846b186820eba18fc31f028e1c143584795955221fc3cf81468f271dfc55841d983b200c23c5caad0db62604441477f893216241b48db08ef735dc57486468eef0ef43bac479076d1dc647181dc80972aa40e88b11009631f21e8caaf0f122994507818084870f44121476b93a6278a3b4caaf093211fa201c56913550bb625289a905d90d4e2018cfd191e2c5c1a941cf839e0b544ee45f38c0217cc44c4767955e22cc698422184422aa23abc6450c86336a3a9caa718b22d945c74745846233f23a0c04f16450886228844d04411c5e38b8621108d1cf61188d748e730d042e247258bba31ca1a4c4ab06922b8a389c9cd13a21fca053cd51014e271226dca111501135e3bb84d709b6096a387c3e308ed069e55487ab034d1c2e02f82cc879b0a8c1e68690854731a415147078d26139a23bc5f308ed0dee2b8837a8def34b432186eb9a6a19d20aec90d1566172c0ae4127824e33f46478b171b911ba633c8ce9191e09846668dc88be3191c6bb8ccd0fb217c2111c91d04451a5e3388693124a139c34b45338a662aca371c9a918d9072633c81c88dbf387466046d79c3a33fa363ce1d127d1b0e70d8cfe89eb30fc27a46b9987e381a351cc2b09e90d461a88d248d3f0d44693400b86a2002a182c3051a491a4e1828d268ce30c140054667900a1da232cc8050ed5191e4028d2288072bdc201463b95ee240a093c1270805038e49080e28b57203c2d545058f4614122a8c55118cd188e6d78ab281e3007c078412b8dde04aa19ec33d156514b65d88ab28803246420044cd974a2aca264ca5518e10cbe1b3832e896333ec559449d9bd22aba1b5c2eb1b1108961b58224821f043c333448b947e2aca210c623156503ee07d8aa4822f044408b4411999e2aca0afcab30bea0fbc0af439980b60c0c28d43778606029439e436f893a2a921adc15f15650b6e23782da84930d04124416182c22ab217fca290ecd040646d8917114100b601681011aae33841a8867105fe358c3498bf5024e3162080c35b005a0e640868de5005a2aa4556835b0b220da440984a5007e15c40dc813f18b614cc46483e708e21afc08084c9099a0dba080c377142201e4047833b152e0e5c2128101077e254a1cccaaf09460da4554807b044a263a1bbc02d155206e42b883991316361c213436f811e107a1adc02d16362aa206ccce90c7633f2016c10d1bca2ab4016835b0df214b430b84110842079406c84531b022fea06cc10d1bca2a9c556802d06b62bc4589841103ca03640868de511ea23f41b78d1700f1036624586f90c9a11c41b480c5018e1e8429e8c85114a2e4c47588e70bc2295c5d08079011603642b383390fae0ddc1cb448b82de2712210c0c5018e31640938903060a2a9c0868de50d92263c00083e1065a0db46108aaf1562295c33882ff1ac61a4c62e87a10a1a14f46cc437790ce10b2111c92504450dbe4e281bd02fe2cda1adc02d16262ab42088c59024e0d6c6ab82d906ee04346f28411155a00b416c803f0c2e2a9c280847106de022c5d180ff0db601dc0348bf908420f9c5d08b9286df31640938411155a00b41ad857105b200fc589836f09162ab462c8127082200b41ad857105b22c4c01f8b9d0046355c481830512da098432c82ff0d26358a245c17704050dde4818305160e19c466f82ff19d2358c65f869286df11c41b48571007e355c4818305021a3794216839706760ce45578de918ba196417f86931ac50d6e30b8b13154e204c551887f05660ddc6a889c5007e029c238835b0f561ea429e8b9311922e84557808b0672122a1adc3690ae232ac4118059974601640988d6e805b31640938903060a0da46658659005a017c6ab82ff0d26358a016c369155a2a9c0868de505b22df467781c30b021634162835b1546191c16c81c3138a024c2b8803f0b660c442d384b5059a0bbc179847100f60dbc6af8bf1005a04c2208caa7021a379455684110f422ab41b484a5038615c461885570c9212c42c48aaf102e248c5588dab02fa1c02208c369007e070c2b8864908222aba147c2d9051d12c625284b1120a2ac45ea8aae8d2f358c17f422384460bfa349cd2709cd1a366968643125119e609389028ca711c41998a968aef34b43218134821b0434171830518b2049c2bb86591a4e139c498464795662a8c01f86f500be0da40e1857108222abc32488c91242248c34488590a9918ee4408dd5101a1e5a086cccd0c76240c182800b0cf2) (q (ReplayFast.packedGroup 6 0x4fc55942798c22082a132cd350b55095e6c186d6845f101430641a19bda0682116cd770b81073e69086ea8377164444941ad9a0e18b46e283ac802b005455641a18d72073a0b3cc33189d049655789a9130625d451086211416213206ec7b10b79005637387e900b600544bd812503420dd446e88db0372059c5588513045a2abc53388b7154e1c8c39680dd18ee23a416f41a1802a1b9c5538733032d057624f8aba824b00540928aa70dce25ec39184710fd504962b881b910b20054359808512f61b9c3f4830300b62a9c39187330e5a03743f58c770a2e06841ba879b071a0cec0928ab10a2615c40dc8c3d121605745578a6705be36b417287cb123505765588513093e05720d0c97b0dce220a042c03f0086068200ac6e7002a0f9c04281ad17ce1ccc55341ad802a1fa4181805b045d02161f386e70fd2016c5808bb90e6606b41ba88dd0d0a164434786190862223c4cf808503762232117c3e707c20f941f1822f07c62acc1f383e5135e1dbc2478c4e845f2ac456e8dab0bc20676557833913220672116c49f0549059e181851682c3120402d86b0802b05845598617002a059c234846f02c208ac1178ab30bc6174a0b0c5910dce00542398167131611a42378ab7045a0dd40b086170fd20c0c585805b0a2e2ac41148b23085a026c5e982ed116908b64418733154d05860b3801508d211bc55b8229045a11cc37381610b220dd4449416182c2220c24087d282cf016c18187e904c904be55989a90999005600a8ab30b9a059c0978333045a08a4064412f82ce262c624401582ce262c00a812f024a095c52b8279052e0c0c02d816716161fa428b4297956236ac29e878118920ccc69b8e1084f3164430b83691125095e0b3898b155e0ce462441678fd20c0c02d8264802b00540b382570581059e3f4830300b6099200ac01502ce107c11682291616262c1608cc90b5e2abc14b8ab3060609e43f4830300b6145a13ccab1135202fc04d8278883f1fa4181805b04c90b064c586e710b2108c213809109221c8c55340158c2e0052132c1b90b51059e0da816715621fa4181805b0a2d059e0b382c1156612940da87e90606216402d857104ca133452b86010fc20b4c6e687210e5e1e240018b590eba38441298255083d0996557833904ca128c2508a270af60712160c167167e00560da830318f200543998aa682cf0c0c0b3873902ce06d42b882c08e732acc32d89a9099a1804390c39111c1047e08d811f0247048c30242c1934a373412285cd0191059e3f483030e422acc42c85710e720b046e6865b0f12295c4d4875d105e133404886df1b2a059c3cb8003007a123c7088b5b14220e3239cc1b501a6379a390c61705251c066ab805e8dd311cc44346df8c021a1c39744af838a02d4257450f955e143c3b4467b99be2aa41518b8f0ef519ce1518cdf155231645528c4316ca2e3c1d246379a5a190c6cd460d8f623712301c6430eb1170669a85ab8c86336a1d6ce511286398c4a78c270759165e19c83968a33129424c8e0e89e7023c52641bf8026003c0df851889d337d455943f599e633d412083f51345037642c80dc89632ab436d8bf8891b10b414a8b26880715a45c44243891e090a1efc3e519b10f6e32c8d75182635921d7c9a715650b1e1658b13058d0e966bb8cf519e62a9c62c88ad0ef50e460dc857113490dc67658a031d990c7e0d386c684c30d4c1308ccc855f0a1457e42a399be1ba20e7c6df034f37e47004171844a07120b6c2d3106500be0178aa68147159c0a186cd08e63672029c7210e3900be1518591039e14fc2c08b2d0a6a164c0178aad0dea2a7c30b8ab305662c4c307861500be014c19c805f106e204c5cb81c50bba05d40b6881f193203c4572842d01222a941408c8917ae093423c82ae80a70c7c5548ab30f260794029817117961c040ca8dab034e14f2029c3390f26207c64c85dd14f605d40468aa514fe2b945a684e91bb609b4644833d00a611e4051431f8f2e263a157c4691a910a8e01781cf1626017c46a87970fad06760e287d718a500be0e782af06e6067402f81d9056617742d18c63054600bc1bf8b22805f0abc55281cf1626017c1b9819d0bba076415985a318c60a8c0178043000a2ab437a87930b2614d42c8831f0b222aa40e7853f0b2606742ee805f06e6076415985a318c60abc1518aa5066e0d0455686f50c2e2acc2798d4b075e039c1d2431f9b162cac239885f027a1e52151caa5000a0dcc0f08aad0dea073c1598b130f2601540128aa908060c7c4c082a306e22a9409e86030ce62b6a1b8c5930a6a1e540be81f885470d0455686f5039e185c559860f0c2a260432685990a9a248c6a58bad0546231a18fc56707210abe0e7819d00be0dcc0ec82b30bba168c63183370682001455686f50c2e2acc589860f0c2a1e4c26c83db095e023c3dc8281055e003411242af925a00945d98d4b055e2aa43cf887f011e1bd42c985350b022b6455080f515321f3c3c8831e855f2eb4151c73905450676006819d055e06740e7861715662ab45898aa3095d0abe1128aa8833b06740e786171566204c02f837303b22ab437a82b316262a9442c82af10fe2a8c2d5884f085215a44c8833915820f7c5f38ce506ae13bc3d6839d085a129404d8237104d0abe54f805f1552003c0068596833b) (ReplayFast.packedGroup 6 0x18dc2f245ff949629a22d5cc430b562a9201ec03d025d179662187531549105e2ee82d30afa1c6420b8d8a8bc71ec42da45d79d562abc75d8c270626104c4ac85190bca144c3b68a9d1d5e18d45c545ab954e31645b280948b43190c33a44c38dce1c9a23bc5e31c750f2672384c50b2e17fa107cc271d56250c5c58383041d097676583c909860a1412e445d955e1b5c32d4173955e009c584817287b73b4433841218c8634b468c8c43154a18dc0c48a830cb20f6c09087608153070c16985dd0ad202a40e182d302fa05b46058d7c88af3b6422b8eaf08ee174c5588ebb09be19dc22e43f187e21862266c5ab099a2ba418344df8ba2256433b8ebc88af3abc2e984570cee174435b445795623af422b89591d7e146476985d6854f1d1c15343dd8b420f7218ac2d30629009e55785dd0ad205f40e182d3196205b40fc80270fae27dc26f87b318162f42107ceab155e3abc2e98a9d0eda144c107835c8daf159c2ee8b2b19621f5a0b9c5dd196205ca0dbc635036d098631d82608d6f146476885d78bae0d72358cab3124222e2341c03f0d051a3e34f84e68d1b3b447578ebf0ce119ce75f835d1da6175a338c5d10ec9081e7238635040d191e04584510849160e19b8aa082670f0409942298a260d72104cded0d1e13142ff42079282191a0adc22b04520824103848d164505660ad815880cb019466144d18ac2160a119c23309a213ba148c6c903b10a2e148828a81b334b438380d90269118e1de846d072d117e22f84631579027619c84710139191e4a7864680cb2ab40328aaf002a340c40983d500ca2abc0e8859111a918be31a894307ae0e0c31746198a3218620dbc94307ae17fa003c1b70ea2001a1dac2310769199e11881c88c8f29f4317420f841e19064ac85d10b423aea2e0ceaf0b8118be4aa8c270a320c4c30cc35d1da2175a2ffc94f184e255418985191da217942ebc76d0a250fc61f889568ba70fc476245d197ca255a2e0cbe51d89165e72889448b0f19c4494456f923a24a22b2c6711249002e00589248a83247449245199e0623c228bcf031201144e78188fa88cf3c1447840719e0a23ea033c06700de01c220fc587083d09e62c682788807100c55743d5893e14621e6c6e114790c9619283cc875b183c2b243678ce62a9a0ecc37303b10d261a48ab0860f0b8c333412b902e04aa112c3670c8100360068224821f1bf408741578386055a171c3530c8d0ace252854080fb01f40e241c9839233f20d6c62d128504be2bc8596824b0cec24e411b807e15c4069c3bb0e2102762168b270116119a032caad002a02740328ab109520be204ecab31026197458d4065802a2ab4152813f156500565568b1b002a12642548ab3154e01944098aaf14ae162c25281d109662a8c4d7804b07ce027458d801509522acc5538065154617f40c982fd095612b456880a1039902762fe8193155e162c41e834d0c421dac62a4065955a019416c8015163612a45598813094a074428089af07ce15c46c385d280cb2ab45538aa510b2378458d801509522acc4098499155e295c25584ad094a17fc4d783e7124624842a681d105fa064c0e68dfd10010056556802f155e0b8c409809d154e0c245518b1b094a295c30882fd013a00bc55782e3002a2ac458d84a503a216441b4883d0c421afc62a89f1049215bc0ee401585c62ac40178aaf10262c6c2528a570c22185c00a809d011e2ab428985490a7e0aec0e88aa7075a2a8c2b7847100c900565568aa50dce005458d85490a6e14fc30786150576185c04e885705c6204c55884a503a200bc55383ad155e2a8c52b83090f1204bc56e856f04421844537892312422f4c35f89d7014a1f4c0ee85d109020ccc092862f0c3221243a485171416301204ecaad060e0b8c4098ab116361294289809d05fa00bc5578a57061218442388720813b2ac4183809d07ce2b740178aae813b0c1c5538aa510b22ac417188131bc200bc5578add124624842a680d3197208c46f082e315620c1c0178aa7154a15c417e80151d762c6c0e882b30a7e152404e81fd1db213bc7358813155e2b744908aa510b2248c2a683090cee3aa42b885131c663c0c1d687d317a6077424080a5000a0ccc31787050c32046c6f281ac860f017c30b8cb885c72acc58d8b3f05fa074402f8c78835b37e466682e30c6a391c67089b7060e0dc41ea870718b224c46e480e5052e06b22b2c5650bae0b7623a82dc883f17dc3ea437180161a3218dc93b06e20c6c2e042658c7633a44dd8b8f083e0992145c28b0859131672384c5034e3942347ce470c6a25020d3c1a70dad1a1649d8371157d188604d845117a518663a386af17ad18461f38dea8bc737bc1f545d3807e317a2e8c81316750a266a182891a81008e011802107a9006e00c801b07a910267198635081117067658ecd12762d14501875083770da40dd45bd807e11c419c8e2316521ada2d7c41f1a6916a65d58d4a8af7063430e451795661d343a58716899b19142d5412393022ab208dc11b0245124667487448863174426e442790262aca116cd2d0459107e1188d76802b016c5588aad027e2acc40981b9002a2164373884f0fbe316c15d859106d2086c591842d075b2acc409802f155e2b7416fc30908010b0603582cc854b204c5d442979aee1bda00ac0151026))) (q (q (ReplayFast.packedGroup 6 0x38cc7238ebd0fb2141439381c91bf2206c69081431a6a1bdc6f283b9081a341c3168dc51282144410383dd1d963b346698521172236d42d5818f008e088a139cccd168612f41b3830708120aec61986f708ba1aac0ec83b90b4613d41d241b5954a1b64559881310b21ac40e1854d124626bc25e40f9956203e4557877e81f339ac76c8c430c7606d4130869318b22a945538b650cf608d42b28d571ac60ee466f85e50c6a38cc0e68e471d7a2ac43bf8ea904e62ac43bf8ea9154a2a9c55686db1cd63b64621863b036a09843498c5916ca19ec11a85651aae358c1dc8cdf0bca18d471981cd1c8e3af4206862d128234b417c85a30a22081c1ee8ecb1d9a17e407c8cd3140a2e4457d870507522fdc66642739a3209cc27a85a30c5a1444103894107ba17e466986371bde0faa17ccd2d1a6a08b466d82731baa2a2c6d142739a322a945538b6518b2310c26641b585fa2ac40c985fd0b160da417c86bf05d2067413981b5014216822d1cdf9045d168602a8c328abf1aac6c943a58c5a157a0c7c4ad031e09621a5c369168507365548ab10b1607442fe819305fa012c1a58b0d04e629d455c80a1095a07321a9cc4306a62a9468683a48a23391c31a8a7c8813310c5528aa718b22d9432c431f99c20c7c55443f19c8e102209bcab3026e210a1eecc270a22104c1ee8ea907e115f62fe8589069a01343e9455f9b26081a2a4cbdf0a590fc675785d307e2137c33b85191d7a19ca0d9c187036514c62fe809b08a22a6c297c827160104de5bf880a80471d241e181368037008c00d4527869a0132288cc270826367c1f841a98d6606a216fcab314ae0b7c6d544c5954a2604437866f098a328a21dcd2d18863164171843a888b0b8c69a43b393460ea208fcca1155e295c55289bd023e14443c5411f93262664650811f154a26045578a57088a26f438282a702560dbc43588730cc6189c633852707650dce2fe83730fda064427b42a7854e2a92294c2fd0e11149e4578a58854f1abc1534511954a260409587470ca20dbc3c088e911ca2cda21dcd350875143e1eb8c2689970df4168c19905a22af2262caa50d4e157a24cc3dd1d510f5e31a83d6836705dc0d9446985a6017c5b9445d8c8636d220bc7f70f0a1e7c5c64367954a2a9c5b28c5918863484333836687932a9c4cb8a2c872b164c2c88810868712942654323803200844e18b051a8d0c7e2f2873c85d30bf44f342a1810e371a00dc01b05420f62167c9a3033509762fe89c284470bf4398420f869a2f741db40478a52011a104c49917b106d61a181dc833b17f417e8193050a36120a0caaf0ace143a012c025155e177432d8cb1036a0b4c557857902fa0da42c887d700aa00dc5918c510405046655286db02822afa048c3e301910096681845d155e00bc6ab877f1d762a9c5528aad0db602445bb8999132625ec5a48ab1033a2aa43ec81190c2e00943d88de50c7634640d3830504c2139c4988df91272358c68385b5154a2a9c048864f1cd6348466f8eab0bca1d5c5c886c31db2081a0cecaa50c661c5443688751311024622e80910efe2aba048caaf012200bc6ab40919cd608245568aa5154e1b6c01287b11c6637e46f2863b1a320c142738d631a0e371408c860f0c2a185c1b48ebb1562069c49889390c5a3aac5578aa51db20674103846908e63b2c766852713fa27ec1678705182a02442be420988ba2a945568aa70db624644cb8be718960dd40ce41b79b161c620cec025155e177419c85110339069e182856482e7016c3fa4143955a303c158853c807b0f0401e40278f623712012c0250efe2aba012c119004a185c55940258232183c5898615155e177432d85370a9214fc2518025155e196c08c8aa5154e18ec68c830504c2139c55686db17f200bc6ab8d630446103431a8e47130237e43218ed91cd6185c75d8ab11d56348466f8aa90fb219bc2f28143080a178c31b8def15f613140d3820f040e3934338825c804b009c0be82d3118e14bc0fc8325004a2c8a08ccaaf06462abc5988aad1a3209846908cdf15522a943218173154e1b6c2f2814302322fe468c863b060a09842738aa9154a05cc3ec8d2119be2abc32d85e50c8a16842b283b9155a190c0a184f5154e04646fc84050bc600bc5588ed91302127c36d8e6b1d763aac7238635128206dc6f78afb034e13141e485d704ba39345a48a84836f355c30c41438fb219146da8d2d1ae904665528aa704122ab44cb8919155e0da436d85dd02320ba407885a3085a2f9c0a14119955e04640178d5682332a945578ab1154e2ab436d865b16720da408c863b1a320c1413084e70aca37944988aa902e61f646908cdf0bca19142d086a31bda1ae418f8ed9093e39ac75d8eab072a069c0db8e3b082e38ca272c301098d082631d8d19060a098427385651bca24c455481730fb2348466f8aaf0cb6179432285a10d46127c7358ebb15623aac0178d570eae37b435c831f1db20e541048e1309c90e566f28ded0f622aa43ec8d830c321dca08cc3391d963b3412e853113f627f408c83948ce338ec6268e328ad31634105452f8f2e263a1cac1df0e0a07bc216839482e72abc017817283eb1af4303419d955e05f42ee819d173e07d46bf44e58a5e0972201caaf093e100c54380e10ad205f42e581c305a6139230ccd1919be) (ReplayFast.packedGroup 6 0x21468c8a410cea0ee42d58db509ea0da43d88cdf0bca2aa455686db0bea3aa45578e47199a15c40e182d31a06173414983e30c6a0abc67682e706fe39ac677837d0b1a041c1268bd3014a02843608037132a0aa40bf81231bf210141e6894f0212011c55789a914aa18ac45b85450906227c1f488ff13de04c46268bc2821338cc2d18511184e115c5c58e4d1ae235cc090819b1aae35944d1887f0e8e318439f4107820e042c08489f900be0b42042caa70bea2ab404281a7002a074417e8b5105ea36e416b82510496063450e80a1091e340c26882c9155e295c552886f0db625ec38a8b4906850b26100824d085614520d3c085188618ec5528aa716ca31640c7869309ce2ab436d8643051634b47548aaf1c8e011c5548cdf0fb2179414b8d550772340c14983e30c6a2a8c4d48d5719b613d40d38e33119e37e43d8822f1cd614444a78c2708ae2e2c7268d711526094e6f28a11023d069e0238aaf1a0626a43c48aa510de2a9c36d897b019e1c545e481a9090e2d244da874f00860da43828ca50bce1b340f8842c810b0b4c0428015169d021655382d303862abc554829305ce0da4635837d0b1a094c1f185f50c42340c5528aad0db6011c359862b034e0fa442c85b9010a2c7421483270261094e16482d30ae2094c043843685930804227844b049a0b244fc4343808e2abc0e8883d068627fa16dc31305f10b261b4805f03860b6c26541a78c2e070c16483030b1a2ab42b88aa512f60da40d3849f155e299c25b8aa7096a12946a289f90bea011c31583e90c420b6c1268b1d17a602940508373038a2654704817f023e384447f8c4c834f070c30b85f5090a15740d385be87d71264755400b8d3e002a1eec31b0d3d0f3672386350f6209921dac3390af223144b4428b9a5a190c2c3427b9a5a333411883a883171b940c54187885a061c145827a874b106471943958c962aa20facaa70e8e07d20dac1b515650cbe25383ed065d0dce3a48da0808f2ac4387804686cf0da425e41a78c56069a1a9c585077e0eda11ac635046906c60c785ae835306a455241af8a22309a003c1af0362001a011c66b00450b9e23782e710890d2e31d83b504c10c6e151867909210c66769893c860f3b4428b42f99da224f2171ceaf11a10afe76c8466850f3b6428c42738b6a165a132c5b5128108d6363894284670b8c11a42179aee08d2102cd831c7905ce181821702e5056e102815a841f08cc55441298c2e04a2104c3731561081e2c4839483e7217c20b41ed8bfe2aca0e4c8170799069e20c83e88317072455241298952062a025ccf319ea090439b40479566011c5568919025200940258aa50dce190c5538bf9132e193c7198c430c7634641828577034e37944988b6518b2063c69086f70d4618b40f68d2d063e34d46da81a103e604dc55485b112ea260c73581c31db22acc5388aa71d7a2ac45c882091c763aa4317831b0d0a21ec30941f395522ac441d8c7d05fa2254052860883db011c5528aa70c9e38cc0258ab3155a1b9c3d88129004a310c31d8d19060a15dc5b28c59031e348437b8bf91bca37e46838dc5132e246476c887f05e20f245a281a712621a8c3168d2d1a6a2f9c62583751cd63af4558877f03da3aa4666862f081238ec22e8b9082c72acc5248a6b105904a602581291566204c55682bf008e0da432e8ab10b1212f2094caad1566012c0238369102619745be404b808e2a94025864f154d012e558877f0f6238cc552804715662a9c2588de51bf2355c621863b18b22d940c78693009604a46668353046a358c6838dc50aca167449c862d155a1b6c6258375132e3aa45578e6b1d7a2ac421d8b911c763b642c485711c2618bc2ad8d93140e3b2c275895b06061c7a094caa5008e2acc55384b1155a1b6c6258375132e24645f38ab103da2a940238ab3154e2ab448c8aaf132e1b6c34c898312ea312c1ba804b0ae2070c32484110252252430d4129955e1e24559812902c62cdc50587cb1586151a094cab314e229ac2d28aa50bde1e244378207148604a43e68ac3137107b62c48c470ae20c9c67682d30c1e18546c5889703ee318c34881f303da175415483bd077e2c9c0cc831900d21192025cab1155216540258ed90f6238cc552804715662a9c2588de51bf2355c621863b19c20ed43498c590bca2d942f882351ac6341c6e285650b3a24e431682fd1d522abc7358ebd1a5a09945c88e3b0abe18ba103cab3190a17bc5bd40238cfe008a0e6c04f0bb107263308a24836b24546c0418f8cce09820c5c369050d011e0238793155d011e556818b1562011c5538aa5156624344bd83690db62d0c169860f0d3212041a68589009a083c3bb88e30e620efc0cc8ced0baa0dfa0c5caad154e2a940238ab3121a25ec1b486db156217f40c7834b102a205c30786150d321e9c240834d0b12384c5978bc70eee238c04d83bf085a062c27f87350a3a06620c7cab314aa15c40e18aad121a0d2c1b48649172503e661984bc808f0da4558858906da3b6407c8aa5154e2d9462c8e33039a3af4621863b00be2ab43bf8aaf1d5239ac69681b51a32190c3cb8305034e2e0c09a82731562073455380f9156616241b48aad0efe2abc0da86431a5a310c31d8d19060a04d41b6805f0f2e2e0c0d38e6b1d523b643d8887f154a1b645b28c590c6a)) (q (ReplayFast.packedGroup 6 0x2d940c7863b0d26337c2f282170cbe355c6b183b9081a37e41168405079a009c0428ab3155a1b6c3d8804702122a940428ab300362a9c55480270bba05f455686db03860b4c2b8804713520da452a897b121a1bb43af8c0716922f746978a6f1326041c55980470ebe29bc55286ed12f626a43c4850d03161acc51281b518761f2c5ab410787fe33b41fb8107176e232c26d41099c6639ac3bf8ebb02162a4c6b98de50c6e260432684c51a31009e00d8aa90fb2310c62c8aa5154e2d940c7863b0d26337c2f282170cbe355c6b183b9081a391c31a80271c66233c7548df9045a08bc2888383010a2acc55686db008e26a433b87b11cd6309c2e8828706ba144c17c85c1171639346b88a931ae6379431b8a11023e3462013caa5154e0214559801b15522ab436d897b1692042402389a914aa22c4555890d1d5218d43ec8c4318b22d940c7863b0d26337c2f282170cbe355c6b183b9081a19dc3d88df91c8e08b420283cd0d3221243af81ed1a5e2f7473589931332253c0138ebb12aa0a1c1ae851305f20c4c6138a7d04ae2a4c6f288b704e20462013c369008e081418e89db02e61ca200dc08515660da4023802705da15c45538aa5155a1b6c0908027003617742c883690d7e15c417480a9165613bc150819b18e9006e73580470cee2a945538aad0db62d9462c8c430c76063c3498ccd0466197c686802704620a5c1dc840d1a5a06c4321859106d21afc6fc80851d52006c00a8d19081236d420283cd129e02a4719822f0a22309c2e88b1b050e0d7428982f906263aec1a684ed049206cc0ee853101210486557802502fa25bc12280430a0220940d4401b9d5239ac0238677154a2a9c55686db16ca3164621863b031e1a4c66682330cbe34340138231052e0ee42068635010a2acc1b482ed0372164435f8df91c8e355c17482d3015208b42778b511c6610141e686150c1e08bc4a78511184e006c5498d731bca09ec31b898119c234640ad811f0b3e30346bc838711d600dc12a8979174d02a62c88369010a2acc0238aa505fa2ab44868d2f1c31023618985d1034d009e5528aa716ca3164621863b031e1a4c66682330cbe190c69684450cea0ee42068df9011a3464204845d080a0f3455686db19be2aa468687b1010a39ac0b68e33004e14446138413059e00bc0548d571d76048413742cf9c6639ac6768635154a2a9c36d8047004a19dc6668d19081215c45b28c5906d21ec46fc80851c8e310c75485d1050e0d7428982f90626170475d8b8b0b120d34726855b1ae202442768d730a620924167426f9ae6042a0b6ce6b19da070c1698047010a2acc01289a90cee190c2b887b11bf22a944bd890d040a3aec16482570a22309c2098955050e0d7428982f906263aa40be85dd153e2cac0b683ff15ca32c430e84ef04da09bc5e942c9956624345498d731bca06242a48d56840b15c41b480470b120d342ad8bc709f6097421640919d5238cc31a86430ae20da43d88df9010a391c0238de51c262a4c2778d711c9a2e2c2e0809107b63aec171836d047a0fc443481890e021e5c0e28037144e1b341d0842d013618e2046caa5154e2d9462c8c430c76063c3498ccd0466197c3218d2d088a19d41dc840d19be2aa42b887b11bf2021455686db05a6070c102817d0bba0ce4017877f03f239ac6ab8ebb008610ec20283cd011a2a942b880851566070c169817d03f2010c55386db008e243452d81a9104a36aa046ce3302162a4c6b98de507120ea44c08a9706de02343a38d64840b2aa45568aa5154e1b6c0428ab319be33345b28047155e3aa433b89a90246355c21d8e6b040a260408f88f7141a282447588ff0f160dbc4c989990e962b144a88829098108165528aa716ca3164621863b031e1a4c66682330cbe190c69684450cea0ee42068df9080a0f344a786350ae20da43d880851c8e011c6f28a9304ae144461385d1050e0d7428982f90626170475d8b8b0b1239342ad820509da13ec434824904ba0eca085c6351c8e095c2888c27082635c408541239566011c091892115b90a8654f8a5085171b7c06483e70821094640b83ae8497144c75d82da848b2abc2ee856703a20e441228b2b05a6196c25182291ab90596319816506b9006e17e85d1050e0d7428982f90626170475d8b8b0e123934140801b1ae108a61ef82a0821739345c5810a83172a944bd818a834f0be4183822883370f841f2857b07bd042e6cf8959050e042c1ae416585f2144a004ca6f0011048e55286db1566011c42c88130a062b72085c51305f20c641f58a8e8123367c5578ea90cee1a32042c617010a0cbc1b4849f0b9619541f7837a810f0f8c2e683690b221afc0488dc707760d04199808716460154617410782fe0b4c3e187c50a96096a042c08505fa11a41af4085988618ec5528aa716ca31640c7869309ce0a2c3218d2d010a3464520867507722ab436d8047155e3aa47238aa90b561ec46da84f5020e340c1f186351cd6048c0238aaf1a0626a40838aa5154e0da455686db12f629545a488b10215048e71988cf0b46253c2888c2708ae2e2c7268d711bf235cc54981891bca355c09180e310fe2f7c261410b9552011c0b28109028e0c0c5464109955e295402387b70f6a1eec38a8b5a820f310c31d8aa5154e2d9462c818f0d26139c14586431a5a) (ReplayFast.packedGroup 6 0xef41e0878914ae2ab4558817b0b7a069425d8e111682023c25f81ef0e8e0bcc0ac80fe81830ddc5974091834e2ab40328aa9012220541848112815f15c409782a9024a0e5a051c03f08e22abc03c812f003e022c04e814901fd01e65578339025e10b40bc8203047602bc2188b26800f070c16c808f047a335407f8bf10e9e25f2000c097038615c46ab80a306d206bc32b8c4702162d0c5588ebb051e000418182c28003069c0168aad00ca337c62c82a30d1e358c0e1857106d219242068df91552164c55380090df219dc75487b114ae38cc01f82d908e239ac0008093138a080c3ec87890ffe04846f2838b1a0e0cec6e2878716be0f4403c8d31010627ac4f487bb0f961f243aa8a930e26051c11684b3000e1d445c789df188a20ac4ba871c80032a9c55681a7038615c41b48649007e0b642388065155204ec3648001065a03045f983c301f2029c323842c8243127445788ef01f3295c3c481210ece127410e8c670c0a2aac47c88cb0579028e0858aae812f070c2b8803f08e2069c5568a5b121a028c1b48649035e06c430a860f1b0210442858601154e24cc1548bb5077e0ef419d841b0832102c1fd81b3018a031c15b813b036a0da401f8d810a1624cc15483bd077e15c42388d8b1c26104430080f9097a025c39a41b580362ac20d9c5bd154e0b645a080f505e6193c5e9862100f609a46c8823916bd06c655681a7014606bc0e1857106d21924486803f188e2d0c5588aa701f32ab4208850b01f227cc30082a9176a0e7c1cd840b07f6111a051c1a7155a243401f8471155e2a9c3bf8cf1076a028c55841af8c2e06a60e18c971919069e55986170b9a18c20cec45507e9066e17c83190cee3af4547418f891e1f420c5c6f917f22a9a029caad0db61e9c3f1898103921a9c437866f00a505ee5598789142214343d08ab31352295c29e8dab105a205c6428219115e2ef20b9c7e31a961ad4073c0e709f1044e557878914ae2ac42c480651552044c0f2879d136620543bc855119161d0c0ca84ab1866100427f82910a4502c6058810682db16e415882fe8177022c23080ba82cb0d3425c415b9566173459e4123956216243be41218256328a05dc14b0175047e723825704e6041c2888c268233391c31a872a82170b640e18a37037e0b1425086c88213309c083c94f0119028e051881501f101960328ab1032617f403d800d09ed019655680650ae200fc16c807b08e20bf40e883691c26316c58d812d176a0aa430a860f065a0efc1de8171012e024c39a8ab70405033e3bb84c681532abc52b88f50bbe127467b406582122abc054807b00ca2acc4d48a5705fa2a9c0e88369001a0b6462d85711636183c085803f15662abc4d48471019e1274083833b11ce23d40ff839712f2191c216410b938a07f46a880a702fe024c2778c6702e20f7c4f88347065a12e46ac8ab70c41042603d81d10b22235400687d6820f2acc55789a90a1a024207ccab30146205c49940b19b8a06ba054c0651566295c48c862281472acc48686ac81232acc52b87890f42284429e82511599021616981c30e160d7a041c235129e35c4287808c80ab127c614403786d2006e2c480f8802b02141b48015155e159c01b8591004a024454f85dd0d7e0ba402a8015004a00dc1748aa5154e2ab436d801b10de2abc1b480830d662f24051874f0bce10b202ac2fd02120a2c02a8434812312942ad40379cd600547558aa9006e18d4723801b0fb2310c62c8aa5154e2d940c7863b0d26337c2f282170cbe355c6b183b9081a024471988cf129e021455686db004a21bc55787b11bf2011c1168405045e1444613877f1d76042c1898a930c8237941438981054e16dc0b24091954a2a9c00d8aad0db600545578339004a21bc2b3836901061acc0d48bc90146307c3a783c107760ef41df846f155e17742f381dd02f61374058852b033100de0428ab300362a9c00a802515462ab2013cb8305890056013801b006e01fc7358aad010a2acc31a8c430c7631645528aa716ca063c34980151a32139c71980470cee197c3d88df91c8e34b4321802f14823aa458d867501220ee42068ebb119e253c4aa828706ba144c17c8313184e29f42d18dc51b6a341c18f8de51bb62604071860a806f009c0838a9f02fa0b4c0dc859106d21afc2b882e901520bf45a886150c1e042401b805504062c8c115848c8213343c2ee822914a1041e75480271cd618d472380a91c6637e43d88d57188631645528aa716ca063c31d86971272233c4a786930aee358c3218d2d008e19dc04281071d52009c73586351c8e02a47198df90f62355c6218c59154a2a9c5b2818f0c761a5c49c88cf129e1a4c2bb8d63155a1b6c0238085156626a433b801b1636024475d8955050e0d7428982f90626309c53e8dc504a6341a083cd191482336c1178511184e174458d82870122092c1ae40918b220da435f82e909de011c1a6819d044613b45cc4027808e19dc00d8c430c7631645528aa716ca063c32f86931bf202145598aa919be1f642f28217004e1e7c312887f114e2ab409184c31a5a0a5c68c881b0c8633b40178d550b560ee42068ea91b6a10141e68091008e26a45528a5512f626fc4da8b4716be1f2c497856a812338cc1178511070639ac0a18c270121009e00d8aa90fb2310c62c8aa5154e)))) (q (q (q (ReplayFast.packedGroup 6 0xeda046c1d7001e004c0468ebb186606442fe834d0b1204840898ad1061a1c6a04bc12f02222acc6968001011e0b543678df9012e26a4365881f03ca346450881a3022a38cc52a890d08b215144bb89f5082a04ac000808f05aa2acc4d48a11103e15140bf825b081e176c1ff8b5d121a1b2c2c8807f17f21d7c1b487e314f21804240861508860c943a0412b9552337c3d0835103aa15dc24a86431a32355c6b18c590546290466d840504ae0b2404a8c450f8a1f0c3548c36822b04445598d2d0002023c16a86cf1bf2025c4d486cb03ae079468c811505fa16440958591031a2acc0f2810f0a7a2ccc6a583690da904ae62c8679060a15dc07c8ce10f4214f41b48d4b0d7e238c0954115956637e40888d2d000226a40f28d191552337c3d083510a7a15dc07c8c650929043e17d810e81f3190c68c8d571ac6316407c822e82232acc000808f05aa26a440f81150222248409789b118ca05bc2a889cf0f4902c63218d2d1a3219e41828577016104be1b4847100020b540b78e13025d04c600086431a5a346466f83510aee19d452082a318b104be6ef819e812f075c00081e505aa346437c86f515961bbc0928a611aae0b14490830105e6337c130860f07b20d442738a41012e358c202822f04ae38cc54989331bc904ae0fb8691177d049637c86f5058d042672385110c6a233c08441218b12309208ec1d7013d044e00081130d4a224443c411382d602046c6409f8ae2373a04cc09f01322b92086c51d0a75042e25283690872166c2ac40fd8002016207cc31b0eb103de2ee8c911a11036602b805d01f903066f287b1021a24e205bc8df078e0a7a058c127039d02be23883331b9a051430840ad85321ba407a40a98002187a051c6c901fd0276307836a812f0a2466d409385ca00fc2b88dcf173a063c451409185aa354405389c5007e05bc2b8818e804b0164012408b811e0bac2ed825e80ef01dc0324079954a1b6c5534059802a011c552836900b201e430b808b0252339c1af86dd06060bc46788c3119f22abc2528207155a0f24032860114e61382045c059027e2aa203ccaad00f22a943738059027e2aa403b407980b201e430b40239b8a35c4011407980b210cc03c8571154a1b9c42c8369002a011c04881c316d2138c0ab815d0aaa2abc103883f154e01d46378a290a9a265c0b689b503be06543ee88c31c2617cc002808b0afd024655286e710b2005403581c305a61a744098d0281171a44688407980b204fc5544077802a2a94553887f079101d600a8aa5154e1b647104065802a36fc0234059955a2acc00a8919008e233425289a90cb5014e00a864f1549008e11a83d7004500f66fc822e806f1ec41324023929e309c4aa8313057e0be4038835c803706541ca400186d2000402f801b034e204c5568065155211c4011802f0001008e55782a514ae26a42dc83090c2201ec3108aa715460b6401f85710386029c0118d9116d610b442c8981028605fc1cb812b0d4e0474708402d97461f4200dc2d9007e070c2b8801b173a2ac40d3800110262ab40328aa908e237c402f877f025216241b48023155e1ac425e8aa710b2140c4d7401b834e0004556806515522a8c5534007956216241b6807b0df60712000c47105b200fc2b881c3012e000430b86150c1e0da400382b7003615c401f80c5155a1be40638aa7007a0da40d381c30c9200dc558802d034e070c2b883690c922a9c062803f05b211c40578053155a0194554817b0f422ac43c9834d0121014e029813a805b2dac16c8471005a022c228829505be342c40a88170d9206f40408093015226842ad864d1c060a3403a858109022dc2016c571007e0b640e180a706d211c42168bf31b9e1b2200dc13b00a60aa2003c3690002183c30a81a70c2e025c0e18571007e0b642388aad00ca2aa455380a314ae192400380a703f62dac0bf802300b20004553800705b200fc2b881c306d2025c30a860f0146185c016807b00360b6401f857103860da405181a7014e07ec2388023005a01ec55686db16d62ac403b808b08a20b7c07f8d0b102a205c0a580b7038a1e9c04984010ab617ac61a407785b2070c05383690ae200fc238842d17e6373c0e240598b7a2ed415486a106760efc1de808b113e03fc3a780b700d201dc03a868300b224641e98949082101662f58bd307f208e2029c3c1007e014c0c18169134202b41014053885a13bc246808b0136052470f403d86d2070c2b8803f05b211c40d38aad155e01e419c8969025e00f400f808b013a0524277898f15ea20740f28053037900b65568471014e008c36d81a71302193425883690c92295c0f0892d03b2321427784b3075e1844300844308020e840988396804707ec1b4805901ed001e03d8d5700ca337c62c83dd0cf20b642b880010c2e2a9c0e180970c2a183c1b480a301b2358c71980070036069c016840d1bf2070c2b883690c921ec47358aad00ca2aa45588ebb0cee05ec2108de50b7a391c6838ea90c6a233c058400785b200fc2b88001034e2a9c0e180970c2a183c1b480a30c9211c405783bd077e2ab4008892d00b60e841ce86890db6008c0478cd5000e03fc0cc89970e9e17a4060402380ca2aa455381a708e200fc1b481c30ae20b6404b80010c2a183c0518649015e185c3448023125a0e8c25e8011001e) (ReplayFast.packedGroup 6 0x2ab4087808506060f22019c75b01b61322004ca1b001100be02585e104622aa46ea8dd309de00cc5598005000217b455789a9005e023c1698a8b00d208c455487d905a6070c025824f138901a6572817f08e2109419d889f136a07bc664404b9baa374c017808f1b8d00ce017800105a611c4039402f87c60f84017823115521f640e1809e805f1b241ef8cf519e608c45548809048e200c3ec82d3000a0f9c0e1809d00d2028c04783e1005e37546e984ef012600cc55983e7013a023c00082d308d60fcc23980a904be1b240258df10c162c0415684d9191212040cc858d0fa9012e235809d062a18546444033955a2acc4d4800100662bac07f89810c160c54165861500de17842ea882d0096055430080ed02962a9c4d186db16020d040b08377104d01be6ea8dd309de023c67a8cf3048e097c54b806f1346030c0564093800211c404940ad84d6322413480eb087d028e55989a9011e00046d585cf1086293c12f8a6f0dc608340ac402f99e608c45548cf51012091c40187d904820b4c047806907ce0f8455989a90002374c311802f02c617845278a910d9207a40f58aad0146126c056847106ea03fc03787d081472acc16986231522293c4d48163013a023c0008aad09361f8c6f88315028e11ac55384b103cd01a6047800105a62abc58485dd103e32c42574005808e023c0ad810301e60f8404e800115620b4c6798005154e01a40f486a480d3028c54b85d500d208f43644069955a37546e984ef01fe03d4034814b0db6012c58085f7069a209a002cab113460d1400280f3155a011c0478dd51ba613bc0ad810307ce08c4554809d00020b4c5418aa709b208f42fe83df15d6260436d8705114a2c041ba8481104e16245e389cb06ee0f1420f804a81e703cc02382311552056c5588dd51ba613bc04784230baa1f6404e81c305a6090467a8cf3048e00fc10f809f19921b2407f8069025e22a2081c23115521f64023809d038603cc0478dd51ba613bc0ad800115620b4c679803f155a087c04f843d0276079c07f80931b8e3324336824f00fa01a40a6814b144e2a9c454804b00b6310436d810308b6146a049c1c3013e00fc2b8808f05a60f941ef8093014606920adc471008d056626c81991912185416640f3808e000416980f308ea11ac0e184d902d503ce07980471ba6056c0ac804705a6023c05c815d008e03cc558823d00660f7a0aec0f509622a9a0adc571007e1a84023803f0ae2023c00082d301460da41c640b9955a062a051c3f901722eec03780a282b303cc1f18ab281e72ac40ad804700020b4c67a8cf3048e13640ac8021055e0a1435285db154e05bc0f481db02d203ca0acc04708e208c455487d9008e2ac411e81c3011e05b467a8cf3048e011c0ac82d3155a2ac411e809d0386268c047824102ba185422f842506562a9c02386c9011e000416981d309620b2c57581e7038a2b94134870282db024409d80a10e05056e559861702b501ce2e6808f09e6108c06d8073134503ce04782d31ba605ac23580f301fe12c409d416b85a633d467982470096066430a82c106bd05a60238ab1029601a40cc846482bb2a9c0888bf882b30f9c5588aad12322acc30b815a82af2464559415185aa0bf40928862828f18543678abc81ef04f455980f706c6108a09fc9190c4504f62e683e3084504c61a083c519d504be23c878c825720b408ec601064501f636483df00f903ce2358c0902a203ca08ac3c9074d044e12b8ab11d7619dc04141118df21bd4162410f8df2163c1624107955e1cec1038a14820334cc2418573061d025e13e81c4811b222c00a4043839a0772015c02b047a2ac2015c02b0086047400a404395662464021800105b205bc01785c9155d010e5598919002e004c0e08d57154a00944c086e70ae20cf431182d302de07e441b8ca70086324a017cab318ca188a015cd5715660234554879f005e075c04b8d57005e02340eb816f170e2ac40158aa6812f2a9402380150cde217c4c086e703e626a419e8a73020204f40b78599170e19f4032402f955e00bc6ab408d9566355c6878aaf03ca02346878aaf1aae2acc17e8701039616440c6800f0026079455386f5021e14f43f18097103604dc30084f718ca36aa04bcab303ca0bf40e582d5059a183c30a818d13420c946878aaf0b2207544d88369121d02360238015067a206c3288aa50c520052020c3690ae206da015caa910fe017c000808f05aa1b3c0eb8ab303ca00ac49189210a7a2794340848900822acc01589190c6a2aa40f2853d121a38cc7238e6b0cee37e4000808f05aa207c75480970f420da428880c1020e309c4678481129e0232020c09d02de04bc572893705020104334835508d62b640cc86150ad100ae37a8ab300562fe4097402b8dea2aa46fc81d702222acc4d48113132612047358aa910fe017c37a8ab3011e0b540f2883f1036041c5ef8651028611cc4bf891f01ea2b3c10c834f1352075c00082d5013e0e04015816f00b627243d241138b9e02a2088c7e30182027c0988e6b012e144461386351c8e1bd433b8df900020b54047881f1d521f8c4318de506ea1ec46838265129e0232083c6351c8e19dc6fc8001011e0b5440f8ea903ae003c0098de50182027c3d88369012e04c42888d07184e09940838ebb186617f41a685890226)) (q (ReplayFast.packedGroup 6 0x28e05680a282f302b4311416d815a0cf20b5c0ad0a59028605680a081c702b40718ab282d302b456e4163815a19245594161815a122a04fc0ad013d057e0568d1b15650576056863c82b702b461c4159815a27ca0abc0ad119102460568090811b02b40464087815a021a042c0ad010901be056806e80d702b40354067815a019a0aac0ad1a7505360568694829702b44694065815a01920a3c0ad02ad018e056806280c302b40304055815a0152029c0ad00a500c60568030828b02b4616413f815a20b209ec0ad0e8500b6056802c827702b421340b7816e1dd448841079a2e0052073cd191a5a190c08340b59bf202d206ec4790a3e125a05acde501b9000e2e084df0336000a00dc50709fa005e07383b68027005c0098aa905ca15c401f80b517da09643ff801a809b1204026410f8902043c3b8404d869a013207fc08f08e203fa094cea9184e0e0c041cebb15622abc75486770105045e7198635035904566968602800b34b40028d750c8636d2083ca41020d044616a80ec821f0f041d8410b88e200fc096807105ca136408583610d9a1a440458b26821715d46b441079b6a00146ba406d80da0e62003caa500f62ac429c8c33000d04160ab83e70b5a005202ec36900b9040e238838e82030f9c0618b350d3503ce172816f17c502fe1de83bf133a061a041c95505b6000a011cdc50046020a021c3690085000e00180bf050d03c60388896808300040204033811e00cc55940b981722aca061c3e7018503b6000881e81d7000460d40e180021b3a044c0010111036e00086a48193000467640c38676249c624400380060d7202ccce101fa34641a8400180020162038c00100b1000e289800300e100be0178ab2815f02bc55940238006008a05fc003057d02ce2588ab2815b000c68140a9822e2aca053c1451565028e1568ab281431004559409f98ca2aca048c75b156502365ff8ab2810f02fc559408598962aca037cb1f156501ae5fd8ab280cf2e14559406597022aca031c9231565018640d8ab280ab2434559405393522aca018c9b3156500b640c8ab2805301fc6fb400988e20b940374003954e014c01880250012005401685f500aa2ac44d48aad132e29cc55286db0c2e0a6c01481f5000607c4141806505e21d2422d80a507a5000e4cb86db03ea2ac400183691182251c30387050e9e081c2f3805c80072d8c4f689ef13e226d408a82490006358202ec42d1645014e0188009005a185c55481d105fa014c2c88293053612dc014821b010d002630b8031002a00b4035800915522d4416b85f505fa018c13f81d100c209e40298591041e0802004c055156200c401289a9155a00544cb8a7312322a9436d8617001207d402e8ab1135230042c98c4680bb0194178874910fa0f4c4a38b6314421a62016c617062a17d402a8ab1006200944d48aad002a265c5398919154a1b6c30b802d0b620f8c60384731b9a0a4c2e687970d82076406481f10d0e017455440318c2e00c404240558c2e10ca024c00100b100c60168617035100b60188369005a173415582b900020f2c6578471011e370c05983e3027a371c033803b078203fc0228b23020a0842018caa7155a023437a801512322f9c5528015096201642e68040805b0da4556890d05560ad415c83030c2e0154085863f03762abc5588aa914aa2a9c018899703a6193c04881ab14e611c441f8049005a29cc5538aa9155e229c083849303be1af437880a2805b35440538571007e00b2018c2b9002a000405084810bea00541b486171862311c2b883110b66169c04f8031125a19941d58bc1088d02865538015011e0282051c94b118636ca050cb7705560ae42a7409f802a1b04050876281270b1c16181d70d9102464cb8aa50db610ba03cc56d182d009e16a802680ef1b6c55340758df21b6c29c4031838e00c2039c5890a4d01be157889680db03fc3a780f480d304fc559401f8032007c01088ec80bb2a94373802500ea01da017c02f12322ab2017c2e901fa00bc00a808f07ce1a942388cc900af16442a9404b80ae017407f402f921a2ab2002c005005e2a9400a864f154d00be553802f0c2e070c1b4863f1562012c002802f155a185c1188aa90fb20b4c0e1811106d201bc0008403007e0f3c03481011ace0d041dd8871178e0ccc036406f805e185c1188aa90fb20b4c0e18cf519e62024401800500960004201806f06d21784177809f0ae229540428241048e374c6ea83010b76057c64088ed0bea11ec048842d17820d5c2368be901c2322429d406f8c2e070c1698aa7155a04443f189931332297a017c06f000a00bc0258aad1566070c52a875f105a2ac4252858906cd01be1188aa90fb2070c16983cf155d012e556800508a6243448383e7156617d455985c3010a0d6c2e38cf519e6091c120812f1ba637541808443033a0662017c601000a0da40e182d30ae200fc0008dd31baa00bc2388369007e15c4069402f934623b420c83fd0bb61754231816b0c4100161188aa919ea33cc169802f154a005402c806f005e009400289a9002a29cc1188aa915062a2c039812900960192039c02f004a00144d4801514e601645528aa7155a12c448c89970db620b45f385e1008101be55985cd0c2e2ab4042830301e201e41e486c480d31294618404b8386005455282d30c2e) (ReplayFast.packedGroup 6 0x2a9c37a802d001200ac5578025155200143d487ab029604dc3f1808d0c021204005816902ae060c55884a503c61624014834d0412006a005c005001600ac5578009004a2aa43d487ab029604dc0168aa7011a1bd43f184810c02070c0a2816102d60da40bd815d1562129429a8029069a006a005ce33005a2a9c0128aa90f3e023431a8cdf18b20f7418d802b0f521eac0a584e71c8e1bd43f18481199a3724735800b1bf202c407383b9081a101401b822f0a2204a42c4802906d201345924005802a009466f8c590636002c1ee8aa9154e000468c84e70c8634b4520867507721034004887f00be0c846fc802b155e0104002801500f6005401c8009005602bc5574039841211c408d400580fe01c404d816100c20774719822f000a372401c868b1999018600a802515522a9c37a800905aa21fc02f832100562abc0b681610a22045c04d8e6b03ba04a41b4806a80832a9c37a8009005a00ac557804100c20d04034844d0bfa14bc6fd4041954e00b40468015154e1bd4000808f05aa038402f802d00f6020c00a8aa7004a2aa40048e6b19be316418d800b07ba000468c84e70c8634b4520867507721034047887f00be0c846fc802b1d522abc33b81611c6601041a68ebb021208bc0028dc908e200fc3e78ccc81072ac41048589005217f41a681dd165e0764240847d08f230cc58081390ab61bec5e980ef038a0ca4203809d05c101fe553808d005901c600a8ab1154e0094554800905aa21fc02f83210dea00b4014807b03ba0824035c015069a16240528aa700e612044f08607061a1c3406c4069815e2ac2030caa7011a00b2020c015154e0094554808f05aa0384016802b155e010400a802b155e014c553802515520024000808f05aa03840168087046e028c2fd825f18c6038c25c828103861aec04e8039047e2faa020cb2f0b5211f423c80a101c607740e1809d007208fc5f585630d7632240cc814e805b354c0388d19004a337c1a88c590636139c0168e331bf20304004802b155e34b43218a410cea02d408b8061002a0024038802515520b5423883690b1201043d487ab0f5a052c25280f10b9e0aba020c015154e00240128aa910fe0b54047847106d200ac557884f00be1b440e18571008201a40b186011a1101a600a847106d2384c03f8ddf190e03c2030cab102da14447358128805b00240158aaf02d612941b48161156216242b8855a80130da400a806908e200540158ea91cd62a9c004808d1c8e01ac7198635004a337c1b8813b1a320d442bb86431a5a0184554802d028631141a58a410cea0ee420688cf129e37e417286d3011e2abc07a8c590e0204541178511184e000c08c8477031202542b880d302a501a601f80148013005401f82a9176a11c42b8813b05ca1b4c04786cf00562abc0048e130d420ef41df85e10bb6101c1fc809b0bce0524085812f0bf6110c2248069183101ae00a8aa70dea00b4030813b00d60da45da8419001101fe15d8b4280b716241a686b4809317f46978ab080570054024817d0e4900a61a685fd08a2188404d852e804b00540128aaf11b201fc68b402581fa346462c8679060a15dc55386431a5a15bc06a80b107720094015814500520052015ce33005638cc20680bf022d00ae7238635081a233a012c0d50106005401281450051009662c812701fa02c402b8025002a051c047805700b62ac40bc85e10ca61a4407540258a2200542388e3301fa34646fc80b5045e0454015807b05d2003401281c48107020c7358c268107104c04140d5999a01fc02b805b1562014c065c01501fa0b9436984ef09b211c4047803f0ae20da406986910cca07740458b5d0bc2179c1918149025617ec34180c306b100a6238801500aa2a9c065802d00c200a458d81bb094a14dc01f8177025624cc35040bf811a02d2041c01500ae2a9c065802d00c202fc03f80e900b6020a05fc8d91bee15c401f81770106162c0c9825d00b6077402a83691266238c02e83a10205016e00a81930b16015c55386f501fa09742fe82f706d20d343bb81070506279c02d808b061612041a9829d049a03da02dc01506d217f40c980fd04ba162c14189e7138e022c13b830b00b62c8c5fe80bf0baa147406a4107802a0d343bb808f03ba2c94329824908fa176c1bc40f78baa0432074c01500fe345a065c0e901960bf42fe868681970bf407480cb069a010c142809b04e903a606582fd01d2279c02b81dc81d3005455880e902c211c40478451023a03da074c0e9002a2abc03f88d881d3005468b8aae8197005407480cd0b16064c0a080af002a17f423880ca81d32ac409e80af155e159c19a80e9002a02bc557807f11b103a60838b6707aa03a423f413d88e20052066c01508e205d2057c01502c2014c05740cb802a033450084a502d604f42f0808f083a03a406584fe8283008400e8aaf066a05020bac3e700aa3732082c17509462d32023c6ff02650096277821e802b2a9c0128015008e2a9455680b3028e1b6c4cb8be7030e178402040ad815a0412017c0ad005d04ae056812a80d302b40344187815a01a2084c0ad021100ce0568032822702b408940b9815a02e2015c0ad005502be05680ae823f02b408f4137815a04da0a1c0ad02862aca059c0ad0165060e05684e8815302b4054417b815a14ca053c0ad014d))) (q (q (ReplayFast.packedGroup 6 0xf841a4803302b61102003c015000a2a9c37983411aae000468c8c590cf20c142bb8d630c8634b42b783b905aa2984151811509ea0b1c1808009114a39ac56a807b0c6a023c01380210c1e0794007811103aa13dc016801502f2001c054402d965e004c23c8589095a0de42844021802a2a9c03d80750389001e19d80a6800700540028009000e000c00086431a3234b42b78c590cf20c142bb8d571ac60ee455382d5011e097c2f0805302b619dc3dc86351cd6229401080c714c20a8c08a84f50025008600a80050012001c0018c59154e000416a8ae500f634646ab8021022a0a8c17e8151134212040b782150426025a010c0150012001455388a51cd600043218d191a5a15bc62c8679060a15dc6ab8d6307720b54047825f0bc2014c0ad86770f7218d427a80139d76391c7548df9080a00dc009812912ee1444719822e800700540008d1918b219e41828aa705aa014c19f808f04be17840ad8ae502fe1ee403d8d2d0a52274c15188a518ce213444f8573067624ac1b681a51c662e0c00181c4800f005400082d515ca01ec0048ab1154e229400b8021002a2ac45538017069a000416a808f04be00241fc840715a60a640034021805a0054002800105aa2ac42c482c705e6008404584d9000e2c9c01a8ab4805b13dc61980810059005e00a8ab100f61be40638c33002d00b63c181c4802f0054558807b001208242c4834d18fe048c042886309022cbc04d80168033005400282d5011e03b416380c7018a1b243eb83310f05002600280011a32002402a8c590cf20c142a081470c6a39ac7198e471aae15dc6b183b9003200bc174817f005a033401c801500aa11c40168aaf00c62374475815500ae13bc08040399bca1a8c4678030803300140008d190012015462c8679060a15042bb8d571ac60ee469681470c6a39ac7198e4712c2258c031837519be0a8c08a84f5119e008c3288df903ca03e42888018806302d402b8511044604a2016c0550159006600a800500aa2a9c047807b05aa11c4056812906da1b240e282c7003224b2011c01500aa051c31a8e331c8e00146ab80011a32316433c83050aee358c2a083b90546045427a88cf05aa379423880ad0342144409485fd014203c200cc03500d9004e6f287b115260062005c015018a031c16a80011c290026696800500120dd401686f90ae200541ba8df90002346462c8679060a150432181351aae358c1dc840d005a031406385811cd61ec423885910546290466d84050b123aec558858d05aa13642c9800b0a7e150c3eb8c170586008c0cc8dc105e62a4c6b98de503121f8c04a8481188a112c06b8b70801700543d880011a32316433c83050a82190c09a8d571ac60ee42068df9006200546ab80010c86346462c8679060a04d46b182a31482336c2028aa7011e03cc005811100462a4c6f288e711d6027c00987b5030100c611286c8805b00542c0858d05aa0b1c01680390a6a00c201cc28f002900b600a82f305aa000426c86ff005a0662011caaf1d52008a018c01508e20b5401f80c901a6147c07f40238cee047c01181591c6500b62ed860f00710066735811e8013002400c8aae804b005406381d880431854180820a80330054002808906ea000416a808f09b201ec07683170f720a044c783ad018e076416384ef03ba0c041a08337064a0edc1b28525025d002600a837500020b54004808f00320c5c1418b9b01321b2c13185e10156005400082d5011e098c0bf808b00f6136423889a105e60c045938021006a07141a3832d019d008600a84710d9a0e4c2b9833b03020acc34d4019802a0b54004847106ea03c46fc800d802a3164228809b050a01ec2388025001a087c1518c1d02e1003600a8de5000a355c0008d1918b219e418284e71ac6341c7358451011e003475484710f62030408a8a93004a087c00c85fd1c66044a00cc0150002179c0a48285013602ec04580db0042006416a84d908e2270c3978081060201f401a8a16804b005400085e702920a1404d80bb01160b5400f802100321364238804908321394397400d802a0b540008089005a10b426b400986ea236c47388eb002a2a9c000808f009a0b5423884d90012005423882d5017202cc00380f502f20e140534009801201240a28061001a05fc06d8ae504b60ffc14182810832103c2168bd304d204946a588e308861f5406e8046801b1a6c0c084a518fe00c2004c015000a355c0008d1918b219e418285771ac638cc004801500f60a8c093800d0d7e333455880530195002608a803d004a39ac03d82d509b218d42a083b9081a023c0268e47119e1444094834d06da1ddc02f801506da01ec55386f9018e352c471802900e600240ee405f804e0b1c30a82f30d120a7403b8d4a80632a9c252803100ca048c5738acb156213c402f4061828a0124553814d027e2ac42528031069a048c63f8acb00bf00a40b9404d802a0b5400084cf005a156a006c015054600340b3404186d2043a012c60f004900e616e8014805b005416a800109aa134c12d402b8b021712012c01505aa01e200dc5ad0029002e0828aae80073aa47358e470c6a37e406088cf129e0da40008d191aae139c5208d63016a14446138129000616241a68c33024204642ad86150c1e2a542b080b719b5002600a8c330d922e0c0c240058192) (ReplayFast.packedGroup 5 0xe00a800b1d762ac40038e6b018e000400180551c66051c03d82d51c2a2abc7548677001e001400086431a3234b42b78d5718b219e418285771ac60ee4206400f8212005402a800500f60b540008e15155e014c6ab8d1918b219e418285771ac638cc3d88dc5001e04546fc8404801f00541b4807b05aa000470a8aaf0546049c0178ccd02de15c406581c5065a04ca005c01500f6001c0638003186617f40a383e7069a1624007800b09020da42be400b802a17f403d8007018e000c619834d0b12003c0a383e70c4239ac37c8aa70012220c239800b06d2037c3c5812d0086008a005c01508e6051c1f3862100aa023c02e80d10076002a007c01500020b54141809915ca02ac284400b808a03ea003c0150006015400282d5000229841638007001639ac31a8e33028e391c6ab8d1918b219e418285771ac6190c696856f07720a8c08a84f5119e337c18082f307ce01ec26c8df901f214440948c330b12059411286ff06d22e0c2ab400b802a01ec00082d51c29001e00a86350006015471981471c8e00146ab80011a32316433c83050aee358c3218d2d0ade0ee416a8a610546045427a88cf058e0c041798aa700f6002400880271cd6183c003800b002a39ac007807b05aa000426c848f0a721e2c2d18511164e016c094400b802a003c00282d514c2123c011400780aa02b2001c0150002023c16a8003155e1ee4076807b00120eb400c8aa706022b544528243002a000416a808f01da17744bb89810036160c1ef80c7161d000e00a800100120b5400186010bfa01245588ebb1c66014c33b833f1cd62a9c141828504d600640928ea910c6021400280010c863464696856f1aae316433c83050aee358c1dc80e51bf204241b480f919be1644087400386d200540048005154e000c4528e6b0002190c68c8d2d0ade355c62c8679060a15dc6b183b9050a0a0c31a80070df2218c042848101ca005c0058677003a09b4597834d068e004c3648115179e0a8a00ec015000a000414286431a3234b42b78d5718b219e418285771ac60ee41418aa701ca120431a82d5004200146ab80011a32316433c83050aee358c31a801d00e6004c08a82a305fa1644027822680431a442778443068200ac1f0882704d2024c30a860f1a560c94098805b054604540094007802a00240028aa70006229473580010c863464696856f1aae316433c83050aee358c1dc8ad500f618d404782d5058e298413382a3022a13d400380250096014470a84f700ee0a6433b808500b6004a003c015000a0b54163826904ce00245538ad5050a0a04141869109de364c1a0882710c6019c3798155000e)) (q (ReplayFast.packedGroup 3 0x3140e8808f0b220884003801500120014553800315520b540008a610df202142c88b510c2a183c17e81d104420ba431a8d5700b215dc6b186431a3234b42b783b919c2316418d811509ea391c00c8aaf1cd612046fc8405006e002c00a8009000a2a9c0018aa905aa000453086f9010a18d468c8d5719c2316418d81151bf201642bb8d630c8634b42b783b909ea391c20280370b220ba417e80191cd601bc719860d0a2204a40148040801711c41b4810f11c6007c0068031074a057a003c007032e220c1f3802f08e63124048817f0186108c127852913422ac40c681810d921fb42b980bd0ab5001e00486f910c5) (ReplayFast.packedGroup 0 0x5568015001200140018aa905aa298437c82fd00322abc5a8860f0c2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000000400000400000000000000000080004a0a00008a4200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000000400000400000000000000000080004a0a00008a4200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000000400000400000000000000000080004a0a00008a4200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 50, 53, 55, 59, 77, 79, 85, 87, 90, 107, 182, 206, 234, 250] 0x40004000000400000400000000000000000080004a0a00008a4200040000000 hsat ?_ (by rfl)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j8.mp hpred)
