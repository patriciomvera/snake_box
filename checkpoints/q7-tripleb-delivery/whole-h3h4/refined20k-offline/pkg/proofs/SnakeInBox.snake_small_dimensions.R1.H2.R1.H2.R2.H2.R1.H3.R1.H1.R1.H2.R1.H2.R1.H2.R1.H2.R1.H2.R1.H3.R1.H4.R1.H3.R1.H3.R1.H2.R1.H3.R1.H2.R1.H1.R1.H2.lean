import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x151872)) (leaf 0x1e22c456831)) (.fork (leaf 0xea1642a845) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x13224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b4558a3) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b3)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642b819) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1816fb2a8)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae15c23817) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x114197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc5a899)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a6ed2a4)) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1642b847) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x15623445883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5702e)) (.fork (leaf 0x1161ab) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b617c2d853) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x101163) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1568fc)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6789f)) (.fork (leaf 0x11718d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xce19431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63746d85b)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c457891) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1776e72a2)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bb)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce39471863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1b435865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x184f022aa)) (leaf 0x17a2d459835)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1b43582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16629451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742d855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394628a5)) (.fork (leaf 0x16625c49883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1111d9)) (.fork (leaf 0x2022043e879) (leaf 0x130830))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17def42a6)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1d232463889)) (.fork (leaf 0xd219c32849) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7506a)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da394718c5)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x112a23)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023045f8b9)) (.fork (leaf 0xea19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744d895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1578fe)) (leaf 0x1722dc59837)) (.fork (leaf 0x1b21642b855) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c63897)) (.fork (leaf 0xf21dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0x129822))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x122894))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x176ee62a2)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f636c6589b)) (.fork (leaf 0x19224444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x1762b45582b) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b7)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21642b819) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15587a)) (leaf 0x1762cc49833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14e29451883) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3746a855)) (.fork (leaf 0xea1cc32835) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2c45688d) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d239452865)) (.fork (leaf 0x12e25449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1101a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19631461883)) (.fork (leaf 0x1ca19422825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x2022043f879) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56831) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x153876)) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29847) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15623c45883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844e899) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x6704e)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c71863)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x188f0a2ac)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181cb)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1942a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1101b9)) (.fork (leaf 0xc21742a84d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0x10616f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6985b)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x152874)) (leaf 0x1762d459893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x87)) (.fork (leaf 0x15e2ac4582b) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b61742d853) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718a3)) (.fork (leaf 0x11318f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1171a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61cc35863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1b627c4d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x185703604)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x11218d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xde1ac3182b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xd619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d432835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14620c11803)) (.fork (leaf 0x1da2f45682d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x1a626c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x2022043c871) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457891) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x154878)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1962ac45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35469855)) (.fork (leaf 0xf21d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2ac4682d) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16228448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023045e8b1)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43683d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x116a2b)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023fc78881)) (.fork (leaf 0x15e2b45588b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f636c698cb)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1518f2)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1642a845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f470881)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b5)) (leaf 0x1722dc53837)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc588af) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 2 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x181efc2a8)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45288d) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239462865)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1d432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17aeee2a4)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623445883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19231c62889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e31c4784f)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee19c2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1887092ac)) (leaf 0x17a2d452835)) (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e2444788b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10f1cb)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e234467851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x20220430841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1776e75cc)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4e899) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469853)) (.fork (leaf 0x1e61cc29833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7)) (.fork (leaf 0x1762bc5582b) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xba16c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x11018f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x17627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1541a815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1857032aa)) (leaf 0x16a2cc52895)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3182b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1da2b45282d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2a81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da39462865)) (.fork (leaf 0x16626c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043e841) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e6f52a6)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae15c29817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xd219c32829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844e891) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d439865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x79072)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x120810))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c678af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18bf102ae)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c63857)) (.fork (leaf 0xf21dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba1542681d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762bc568ab) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca35462845)) (.fork (leaf 0xd219c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2844f81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x176ee65ca)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6585b)) (.fork (leaf 0x15226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a824))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b9)) (leaf 0x1722dc4b837)) (.fork (leaf 0xc21642a819) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1558fa)) (leaf 0x1722d459835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15629451883) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3b472865)) (.fork (leaf 0x16625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc35867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1101d9)) (.fork (leaf 0x2022043f841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1538f6)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae15c29847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433865) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e899) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x72064)) (.fork (leaf 0x15a2ac5288d) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x118a2f)) (.fork (leaf 0xda19431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x106a0b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xae15429813) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15787e)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de344678cb)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a89d)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc21742681d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1528f4)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1642b853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639471863)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1181ed)) (.fork (leaf 0x17627c4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15687c)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11518d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d42a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1da2b44682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c841) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c457831) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1548f8)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227448821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x110197) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45582d) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x1a228448889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x18ff1862e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e27c4788b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe61ac33863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc5582f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xc217c2d857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16a2744c895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2b45582b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7635a867086371d0c0c643198fbe1f8c5d343159f8e14747e44303a03a067480f43018ebe2a5a17ec8231042062217cc81f103a062217bcc2108b10bce3e78c510fa10bbe3728c410dc50ae645f82b885db04a40c642eb8566081a16dc999103e1afc33842cd932e0622165cb95058e305c1d342c787562e52162c19d0bb105ce0b98749172d0b0e25c8207173501d65cb84e909e201d428c818a857f064c409873b0e690af659a8b1a85772e443ad87ce857308cc16d42b7886e10cc0c542b597362c846398b1c856729445298188855f2d2c5cd429193960a42155c159135e0a464e7818c851f2e443ec8c4d0fa50a2e0978131031509f6603883484f70a745f7829884df12e45278b9684db257c5ca4159935605644d7426b87ba0f640c3426987620edc0c54267a07e413a0ecc1d91d31098e0ec8e9684b3076474a425783b23a4a12ac1d91d21069e0d38db084a7069c6d74251834e36b2127c1a71b5509360d38da8838307046d1424783823682122c1c11b3d09060e08d9c847307046cd41c983923612118c1c91b0508b60e48d80845707246bf4229839235f2112c00b1ae9088e0ee8d208443077468f421983ba347210bc1dd1a35085607b8cfe83ab0754677421383aa33b20ebc1d719c1077e0eb8cde839733440ef81cb1985083e0ef8cbe841b2e1c1a2405b9716016a105c34311f62e5a104cb350d0a20d2103cb4b12162a5a101c0a5092a0482100c9831316122c22b41fd88ce11620fccb910fb230f43eb41f58da62dac45141f187d2061a0f6c7550fad07ae5ca856306b20e92036c06d030d07a67558ead03cf24341ad8b9483b33a340008e8e83a7081c5c840258242009409341d1971e1ee461b87b6839b33dc3438cf8839335e40c98d7a8383365c6cc81838ec2060c5c841bd9b0e2fa46c441b39b6636d40d7c1af037a2e3c3bf8b90834f36940cb8da6820335946b18be11a7503ee0808d4e8017002c6af8d4f021a002c0e781dd1abe03ec6888d211a66002c0ee80f71abe03ec6b08d471a9234ec6978d1f03ce343a086cd2517be349a07dcd4f1a0e2f44684400b83d203ec0ee8d23039e34540ec8d0503aa33d408681b3038207240e681a7001641348258c848017002c64941a7834e32820e6c1d1195507260e68cb88383072466441b383663362086c1d319cd03ee0ee81cf01ee07540eb8d371a7234946938d211a22344c6838d0119de338408681cb038233046618cbd196203ec657410d99a2043466541e983ba073c07b8d4b1a9a34ec0f18d331a42344c0f3ccff19ee2f2467c41e39a7634945ec8d2683bf077c656818f195d077e0e08cb083bb345c0ca8d18839f03dc0ec8d0281ef07740ef81cf039607046698cd5199a33046618cbd196203dc65741df83ae338a0eec1d519e107660ec81d703a633920ecc1d519e5075e66d800319b90756674819119d5074e0d981cf19ad06ce0e481b3198d07260e681c9196d07360e881cd195107460e881d32096412464141d3801632420e8c1a7193d073e0d981cb198906ce0e481b3196907260e681c9194d07360e681cf2092411c64041cf8016323a0e6c1a71939072e0d981c1196506ce0e481b3194907260e481cb208e411463f41cb801632320e4c1a7193507060d98ca303820724821904118f507260058c888383069c64b41b383660704822904318f907060058c8a836732640d3cb8b1929002e5c38c868013002461a800a833f0024619800a833b0024618800a83370024617800a83330024613800a800f0024606800a800b00145db8006832f00145da8006832b00145d98006800700145d88006800300045d78002832700045d68002832300045d58002831f00045d48002831b2e345c48ba283172e2c5c38ba083132e245c68b9e830f2e1c5c58b9c830b2dd4005417d947e002a0b5c925000d0586491800682bf247c0034159923a001a0abc91b000d055648c800682a7245c0034151922a001a0a7c913000d053646f800a82971dcc00341458eda001a0a1c769000d0506397800282731cb400141378d62001a094c6af000d04963528006823719ac00141198cd2000a08ac65f000d044632e8006821f196c003410b8cb2001a084c657000d041e3288006820b193c00341038c32000a07dc60f000503de306800281eb001c305800481e3001c304800481db001c303800481cf001c302800481cb001c301800481c7001c3008004817f000c2ff80008177000c2fe80008173000c2fd8000816f000c2fc8000816b000c2fb80008167177400440b189520022057c4a7001102b61b7800481570dac00240a986d2001204bc3670009024e1b2800481230d8c002408f86c20012045c32b00010216194800080fb0c9c000407b8646000203cc199000901de0cb800480eb06540024073831a0012038c18b000901be0ac800080db055c000406b82aa0002034c0bb0009019e05c800480cb02dc0024063816a0012030c0b30009017e0588004809302b4002404581560012021c0a9000900fe0398004805301bc002402780ce0012012c0630009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb9c21b8b8e80db2e642998539038a01b201ac031006600d4250415b832606dc0bd815a8a1b0004494890711e110765c887dd0839141e1f5848b08ad10c60008430883f11bc2084409971e1f8420f43f1832210221eac0db04920c1c0e182dc86cf064c1b3407f8322028c03f4059832201621d5c3f117350e9e0bb83d4864f2a9455383ab074d0026004832685770aec5c8431d83220c72161c4ad05850b6e0c882da87af141c2868292810f034c0c880a107ae08fc043452b8dce30fc37642bf94a60afa05ec195017914a63e98b908a431f645c84007800e238228ec7d5172114663eb8b908a271eec5c7450f800223c20cdc19b15d5142e5398b96833b06745ae4509800a249a27fc959172913f60ca86b2865b000419644fb8006198a0ccc199148113e64ad8b9489d313a45cb44f78326056a27ac1970eed13ce0c8807e89e3063c01544ef89e22e5a273c4e7172d13b62768b9689d713ac5cb44e589de2e5a271c19b0af907860f08b8e89c314c45cc44d38a662e62266c1930e69132e29c8b98899329dc5cb44c78f6e2e3a262c7b1171d12fe3dc8b8e897b1ecc5c744bb94f22e5a0cfc19f16e50eb61d68b9489670e945ca44af963a2e6a255cb21173512a658c8b9a888f2c8c5cd422d963e2e6a10ccb1b1735075e0c88670821b00242f140c7845a031c6b681011ac635946b787131a9e354c69f81d71a4a037469340c7888e08646a7810d088e031c0eb8d411a52085c01f81cd0426077c234820f19762ef465e410d9a7634fc08681d6818f34940638d26894f08cc252c30705b9076e0ed8b8e89472e6c5a6881b07f5035606c80d5030d12861908b8e893f2dac22b449d8626013c090449b9bd21f946f5448d896e061a242c0090bc507b65c887dd03d9050e5c8828f02861f840c6448393b2277c5d3446988d2333a10cc2191aad0e461c8901288fb0e448084447843235620e6c1cd19f500fe2238d0a807700ec01f838288f70294189829288f31f445c843dd81be08fc1ee4289850a2fac14444779dfa0ee477f43dd83220f7404344759c6e219471c43a99e9a27447a742cb804a062a112c381012e0e0a110ce73062239c210ace431c8a38dc71c8e2b1812388a0f1c45717ae11820eec56f15ba2e520e7cb95091e0b2a0e4c9cd13922e9a0e0cb97067a146427641bd814a174c14941a7835a0b8416c417397221d7c1cc4171835a0b4a07fc3a9172903ee0c7861e81ef05c40b98b8e801706f423a81a7038207546ca81c90442085400580f7039e07746ba8d631aee34940f180fb1a4e359436c8cf881f733fc68980fb1a4a358c07f8d0681f734846878d1f1a6a351c07d8d5a842b085469782250202350a110c225020208846a38d5d001635da23ac1b31b7d06f66e98dd108ea37040de8dc288eb07546c8824704a608c60d98dbc83ab08c423a82191aba07541108d4888eb35cc10c8d571a9e35c46b28be31ac508660ea8d451a86078c0ebc1cb1a5507560e582151a61072e10c847508ee07540eb8469039511de0e68cfc88eb111c68644699996015c666445f9cfe001c74044539d72001475d44519f0612647c0444f88a2113c5cb8fe315963f92228cb8f1fc6155c7f2444f9fc60e6c7f2439187222e6a224d02f033e40c2111d037001240e2110c2151a6a088c22381cf1a2108561108449039a0852224cd0f088f341c0538d088873358c6b2871f0e320632043c08700fd10de31186e4886b0634219c195031510c61a9832c884f2e6c4c183f0883f18943dd441d8eaa1f52209c001082510364b3840c88270cdc196441188e21a04374440f9f8e14847e4440d92da0632204c9890cf619c2203c6f30dd1101635a86b70311100e5cb8a7518c229da0a1cb910732050c3e94401879e0f140c543ff877e02740c543fd9e9a27847a743fb97362c646378b2083e30f940f843f99732158c29c43f587ea2e5a165cb9504d2062c02582ca8127108c049842887ef1ed45c743f596662e6a1f9c70d031908de11a8237030d0fc65978a4316450fbe06d845a87db14fc2a58ba487cf0a8c0b4828887c709240e1830705a1016611b807e80af016402b8b9087c32e5c2a384b509d1033628c851b0315032606480cd030d0f7e4d78c6113610f6e134838287b329c45cb43d585460a6a1dfc293053201cc1ddc2a503150eae38d871d174d0e9e5558aa7154a2aa40c687150e2e2e9a1d1cfc7155a3f221d0c9dd13c606321cec283178e0a1a1cdc54917310e663e78b90872f14c45cc405980b219145ca426f84de14c2166c99905990e5680a85d5202d0e468068b37201d0dde2b18376871f0e9c5ca432794660c9a1c6cdef1c090e2e71b82a91c710aee3bc82ba86ff1c3c388832486fb28c4506437786b20eba1bacadf06c90dbe33982da86db148c5d2436b9536319454f43698f020d9e39e8734864f23541934365973214bc614853286c714bc5cc43619fee066c7fc435f98060b4a1aecf4d08723d3a1adcfc71f922aec55e818c857322bc18282b886ab2c7462f8b228693116c60f8456868b3c8479a43439f1a06647c7432fa0320cba19fc90103190cee5ca856d074d0c0e1819022865f0c0c810432b954e2a945d343298d761b9a15fc7790eb60afa193cb6516f10c965a48b43174d0c8e16a8bff05a10c8645786b90dcd0c7e54c8c791539)) (q (ReplayFast.packedGroup 6 0x138461684d28c230ecc1da8ba48817082c20586871355157e23782f785ee116a1eccb97165e23dc1ec400b81ee157c30a8dd50c261844005461583be002a309c21b1b8114be5cc8f9909723e6a07bcd8701ee3622133c52f173100fe309803f0c4e099a309cb8f04ce010401f461183aa031a023c1ad0ac614ea016c047005a13c2307c47f08c505560aa8a9e8c1b0144017c02f09e1182e386810f0dd518263878711174d181e10586058d0a26aa301cc3f136518060dd830b06450e6e1cd8b968bff045408786e285e70bcc5c845fd97221f743aa847882ab055454b45fb973206b42a384e083c7121c0f145f9948612ba2e6c3050b9917de3ee818c8beb3f3c7e883151f6e3eea10fc8f30a1d07366f4821f1bd5072e7968f411ead04060e58101039917ce76d8ef08be337a43fb8dea8bdf1d04104c8bb0411086e6f4821b1bd517b67a684451e9d17ae7d58fba8bd3029409045e79c1e385a1d0cf4d07423d3a2f2c16f09c9145617f830f0a290926124824b030d178e11e823f030d178604c80bc8a2f1cec0c445158a2e14522efc4cd031117760c6829111fe271a2edc30b024117667a28f5a8baf3a6c1058e9c8b9b06ec168410b897a042c25f45cb83762e4228ac515174917263bc877d0311171e70b8e2a8a9315245cc45c585a22fcc16b45c3973206b45cc8547072d16de2db8b988b831a1445d86e48b6f06ec2b683628b6722bc2d943f58b6e0fd22ddc0db060e0482208c46f0e161042262cb97099216540848111098916e62a7803d070116d614b8bed053116ce3bd88a28b53070c0e281f0880f12e42d4431d8cf6101c18e45b18d1e1c2c38445af97222b6c0b94177854605dc2c945ab8f121e1c0c445a98a922e443c584e0835306a40c345a7864e1654312852a8b4b122c06284628b470c1416e41378f061e040c440cb8f461ea41ec4007825204dc003405987d2032c02c45a1870630441c343678f020d9a2cfc6810e161ba22cec6d3142a1a0438588af0dd1166e264815f07b116662a285488aaf29142ab45978baa12a22cacaa9155606322c9c29b17a60a7229ec0cf0a79155e47b850c8a9313845fb84ca891b12d42464335866a0cb22a1c0db0916118a02cc0a301060162137ca4304de15145cb453d806206fc2784539949629340c445379eb63d741ae8f411e4a3cb229ac545173212b41fc45339e523d0a298cf291e7911a67818f1888bf3b5c77644539dae3bca12ac25508a5113e71e8e50889338f472b44359c26389a1e7ce131c5908e611c8e04878b371c6f0422b9b8e376a110c2210a923cfa110c2210a863caa110c20f0a7a3c6a107c1e90a723c120f4c1e908be3bba0f4c1e9041e08ac1108ea283d307a476c420f8722083c29b8e6887230dbc29a8e5286df09342998e3e849b09342988e28849b09342348e14849b08e42278e06847306cc1268df0836706cc11c8ddc836708a40d98dc88057063c028802a86d30f3c4b58975078a10d21b0c1910d160dba0c9c193149a20841b443478bb60d1a0a4c5db0291072e0e58556839b072c6a981cd089235aa114c1cb04520d846aa426384c60e422a5c2630a951146228854a8b233f0c7ea458f9f8a3f4a2c6cfc31fa5162e7d18fb48b133e8c7d945879ee2095a2c2cf491ec1160e7a58f5e8b033d247af457f9e423cda2becef91e1d15ee77d8f0e8af33bec7884577849e3b8a0ecce5d03b115d672f81d88ae738d4723456f9c6a39222b3ce0d1c3d002e0058dfc8abf002c6fd45579aa608a20e5c557039634b22abcd291a81088e813822284a740941114247a04e40aa118d0252055031e0638de483bf031c6f1400b818e002c6f341d583be372a063c5570462094c12380c703aa364a2abc1df1b9d15560ef8dcc844740a41114303a0360c0a1c8d00b0721152e804839088fb401423e42639fc2098a228cfdf04c509667ed825884af3dfc12b42519efa09421a1cf7b068611447c3434386863e4a2a4cf270a873c5c29ecf010a733bac22fc1e91da9093e754824e848b3a9c12242419d4a0902229cea1045507a6110845f08a63a7c0f48eae88a7114c75e445f9d8e3b220ecce6f03b1085e7368216842739ac10942559cce083a110c53704aa117c73282211ce9117e22f8e828a6f393c29ace3b0a673894298ce1108d3380c227cded049b376411cc1b31b8908a66b481cc836711240d9824d0472362c6b38228836706cc6db44499aa20d866948d3c807f32f401f4267997600fa111c2670446112481a4223844640f2133c26706c211248194361844640ea131c2631fea113c7f5426386c23ffa12cc2591fe6113c7f4425986c23ff212bc25708a23e2a12bc3431f2d094612884511f1109461a18f94849f093c12881e91d6d09462298ec4849f3b1c7684245848a093c0f48eb4849f114c76142459d8e3b3a120c241048a07a4759424588a63b02120cec71d9908ae115824103d23ac2120c4531d7d08ae7638eca83b3076411582211cf908ae22f8e8a842f098c10b82211cf5085e22f8e888427096410982211cf1084e22f8e86841f095c10782211ced083e22f8e8483bf077c12880c71b1e09120efc1b31b7507360e6824f048208ac6c641cd836636e201fc217007e073410981df041e11a225cc4b914922e5a297cfed03ba3fba250cf7708e23dd2173c2e305c2) (ReplayFast.packedGroup 6 0xa1e15182868cd719ac15545e181121782373c9cb0dcd1c5e7db85351f491c5618382928a7302d405c87790e7a1d6429c470781321a4a382cb6b0cc11c0e15382a1174903fe5ca83ad178603fa380c813102a0622315c7dd09e915c65ca857100aa12ca266c75d0999167e3158c370b3d108e052848b0845175e73182f51cc1031e2eb80c70dfe377a063c0c71bed1bfe6f48deb1bae2fec6ea45df9e2a0fac78943399f8e0ce47e445398a72177a37ecaab0b2a1a04155414185c2036c0d684a68237046c0a08188837308d426181b88df307742b18a9e83af2e6c521852e818306c406040bd972a015424784b280c719ec0eb404380ca018c02180bc8def06ec16e46df891600921afc3d1090e1b7a174c0d105d20b561af82d48b4708cc2d146f58d72228a379c0690de33d5c7ac83a91e7214c2377cb8f0fba1d0c25f46e791f21552370c46d17491b7e23384608dbb2e4446981728db703442af462b8d021c2c375461d972e2cbc2ca862b0cca1d0c30e46d98982130c3504573930615ca36bc0db0c0119461698bdb05b115ce597852e8adf15cc2b78e371c7238bc6048e2285772e4456d82ba8b13004400b81f106a6121c211452f9736086462e8446859707c4245809305951286250852e84af095c297424184ae1622109c2130481077e0ef8df68baf031c6fc452f8ca214ba1a1c6511f61093e1a18f531ed5091612285d7049e3b9236ac2451dc1194e1228ede86870d0c32942519ede0942350c0df0d410bd617a88bf171d18a65978628874b0dac5ca8a9f15362b7c0f383a48c5718ac5cb460d85c603440dd85a28183030430646178c2e2e622fcc5f9173518fe31f8b9a8cbb15145cc459997362cbc5218b1a896316645cc433589820cd2218c96b080225d42bb43398a4e1972125c4b507a60ce4218407f8496037c1f4807e86af12c41f2835708250c362b5830d09091a66405873b0f0213322abc9810aad14d629a8b988487090c0d7889105a10836105820c878b03dc1e242db8cf61a6416d46d187a610ba367c1830ebe0c1c14e46cd9696111a22ec0db08b91b2e59a822c8d932d3c11646c78982130c0c346c18d3e170235ec55b0ad21a8a059cb9909c20d8c059855917491ade5978b9a8d671b14463881b0b651ac65cd897b169617e2357cb4b05691ab65cc86ab8a8a1382354cf6d04a11a9e32183988d4b014c27846a385ca0b7c5d246a181c2061a34fc62707011a764bd8b9a879b1f8428e427b860e09ea1e4c48f08c50a1606980d7030d08e6250858884373b4c76d41b387920f345d2412b836608e41c6821b1ba901260938bc30255010e021804905091a567ab80698ca63da41a1406380c601a4142406580be019414246938042006418383be8d231ba461b86ea8bef1f842fb414b829606322f0c021003e00641dd85e08d1f359409d8d62833f2cec0cf43cd9dfa0f3477f43c99dfe0f2477e468d9dfa306c77f41d3972206ec0e9468b946228545064281860e049a030c28100c20a1a344cb350c09178614585e087770a8c1dd468397221f743a98518819326344c88188806307140068031019119fe5ca80ff182a0e3a33ecb4b075519e618382a70b7e029414c467781ae13c2064c187019213c233ac6410ce71df4337c62301f5058e0b181e4881f034c337436d9f8e3f24207836c8ce3110c162466f814213ca32ec52503162aec32e403b844a00ec0c5466d8ca23eba0e9c56d03a519ae340818c8677015419d450b8a162e5a334c1e706b2199e5508c4d153519965cb8b2f1486142a331c8ab0d0a1b9232fcb8f0a9e197a285c50b189212ea330c81b169a2c92001c003087e062a32fc03d03b51976001818c8cb723dc59789b285370a6c5e682968caf0c4446386568cb32b6c1034657814a0a4a32ac62305f9180e7738f091da6117a04dc12f0136049a117cde91bd6089c117818a8b1712541f9c0a5084504d638583f2826704cc09a8ba4866b0f4c1ab83348b0f2b2c26941ab971e05bc01981ab03b515de0cb818c8acf2cd430345558c0626b2250c4a10b0d0d0e250834281ef03dc2aa42558bae0952120c5d7048109162eb824483d3175c2bb41df81ee077a0eac0f703a9031e07b80c6807f03dc2eb803f03d1093607b803f0499088601f85d701ee0882107c03f01ee175c1078f18872303dc01f839086df00fc07b836f1ca108e607b803f047106ce07b803f036508a607b803f0451040607b803f02011146005856684cf099c228426384ce098a2a5c2670a95096613382588a5f14bc2c545898a5e1622128c4a104a1095e2508f7304ad194e2978f9e8ca314bc7d045cf8d7a1b040c444918b9e15842488317021906e60bf84f6836b06d40dc81868c9f2e642a282d309c2193606f80e10919192e0e181c5030d19265c7855303b600f402082ee88130e2c72143f7971e102431287e107ed191e24384568c8b261c4c481888c7f2d342fccb2f0bf118e65c7851307ef31241fb43699dfa0da477f4635973215b40df83628c0b2854302463180621682220cb950c862b6c27f443b887611045d2462f9736206c5a784a88c5b35943898d628c57290c2ca84c88c5314e40c488f714f5187e0dd830505b1187647c818c897b2e3c31188bb0979186e18380c305ad186601f80f703660e3411c849b1bad185e2a781ad0c2b))) (q (q (ReplayFast.packedGroup 6 0x1c1238ecf471eb5127606a849c878f383c126838b0ec5066638e819887831c0c1e383c08aeb008404c83be8a7303b4071866a860702fc40e8538806300440078030848b15d412241d983b209120f4c57503d1091e181824684630c0c11844518f0611423b0c7831e651d763c18f3083bf077c3c340c7818e1e1a10bce5b042d1d366fa87848a431d845ca450f8a1e2e620fcc1f90a411cce06e87768c1b08ec3a64573901e1ea228cc72f1731133e2b98b9a87a708cc30643678972133a198c33107a5046e40b8a470eba0d9a081c10302350dbe5c888c30a31095624785ba8347027c0904095812a1ec20cfca1d033d06860d0873282cb0dbc12a4033834600ca09dc13b02c9177e2ef85088427390410943c187820eea284c2910b2a14240c647d58d7e1b0c0c447d3846605aa1e7c9cf13610e361c683ce80d33c940344509920623e428447899e121e223e8c411031914966b2813d1ac5113e227825488673f1c7e4835b0a4e149421941cb955224045504069839601a2372c3431f7d113e3dc844e8d1b3b4c5ca8ee908ee11a20a5cefd1dfe052c2ef46099562182222dc45b0dc9180e3c4868d0c051a4e34982ca8f9f3bc43e147cd8bc60b72221cf4d1e9e10f621e844317491f2e0cb818a8f93396410b47c78916036c0f884568f8b37cc3c247c39e0e1e22101c31304051f065cd8b4d05f20fea1e0c3c10e0511ee4f18338852b2ff414a417b846a05ec23d47bf8916035422b47bd871a38623ddca6b14ce26aa353c8cb0d4d1ee61c68434887f3d347a785ed087d1ede24580db08ad0f7605183dc8f6b3b74778443f93c610fa3bac68113c60f7a14bc775052d1ece78387891e590b1e5ca834d07620b1a0d5cb8f05c206aa3d8c08109e501ce05280728f5f2e6c38082bc865b0d4c1964391872209523d6c5250a4e062a32bc311118e195c5fe80a5052914a62948b9088fb3cbc7a086f108fa3d5a3d5c0c305c6129a234c45f08d10e0623783808f5308ec18382d088b3116461087948f4f02640c542bb9722190c15d47a5860e036c16847a38c4a1e86386852a8f3f23f410f479d8d3e1b92276c4ed172d050e0f68b91031a18dc0a14513971e1f743a08512890304d4295445b82121ba2055c48108ca116a048c09101551e6e04983be88b3287c50a84588f332854372479785221a041ef47778d8a1dda3caca1f142a116a30fc2330c3d000e7a68f4f0bda000c1d0415d82ea0572055c0ab084912ee5cb88f909751e4e27b87918dce19aa3c7c5d507551e3638185928ee31fac3f9818c8dc704d437445e9891617a2323c3eb1306191a083c1070dc51dbe4e087708c0b23dc3024619957606322efc96b031911f61ae8f24865f11f419745d78ad218420afc48b07dd016e02b805a82571dbc0af812a8aff1dbc0af861888d3177c23444518bbe15fa1a2c5df068909360af876f049908862ef876f02be175c110439182be1dbc1c8436f82be1dbc1b7410182be04021c6c76f07190e563b7845080171dbc0058e0d1c410c0e1ca8302865f0e5419747898bbe3c723c3c76f1c151e163b78e088f07177c78f477f8bfe13e20abc5ff052206340ab89b08ef3242c5504777891e115a375c45917ba11822dcc48f01b6115a27bc75515561baa0b2c099024503660b284f6806700cc06c444981aa115a107c46f0b7100fe3b785df02be00fc2348773041d084e22482128eeb060c1cc4493892604320c0c1810b2505760ae84f68d972e6c4c186ca8ee73b9c3468ee886770cec5ca45178c46145a3b8c977142a26ba3b7cdff04763802277cb990a9e1522204ce231c5e1022276c4ef17d613b23b6c1830b251dae1dd82888ed319b47df4767925224ac0c444bb972e2aa425d4765860e0a1416b41a9836206a23b1c44f04a901063138041171d1d863088ba50ab60eb233ac6c3125619d2287c48d0c961382216cb971552142a0b0c42b17a610b20a8c15102c2199a0b5c30701b617120a9c15302d6199a0b3c48f018a116a064c1890192143a0adc16702b51d6606d85cc8eaf0eec14e42298452057e69280dd1a4d053e0a7815f0ccd1c5605287148ea7194c77a462d919a2e9a2f2cb970a8e1792114c229020218b46a747358d42121c39a47518a9e134a3a7c1bb0b451d3617e87388dd72a746338a9e83832e5c19e81c117d613ba370c6eb0dd21a4402082f503b515de23286e0887f10fc4ee857687e7174c1f9474b86b2174c2c544019dfa100477f47498426390472a44319dfa10c477f42138bae084a12ac5d704a9085e2eb82168aeb175c2ba41d98bae076201fc5d7007d083e2eb820e8e8b2c9c304468b8d761a2a2bbc57703150f4e1e9873f86960cb239ec48d0a8a14ea39cc30505a1036606c804f09e11cde05282808e6b119c1e884628e670b842d1473197362cd44bd84ae8e5f15b41b242bd9736260c15e45db80aa176a396cb9b16d6263c254463b972e05b428d84e48bcf0ea479c42159c86085423a85e6897312e45cc43cd972218ec1e6451997221d543f385188e5715442a284028e532e642a781ad09c112fe6f487ff1bd5052e77e89751dfd042e085814b097d1c9e2fb81d08e4b2a5c63a8a9886733f1c7e48abd06711486290851900ae077425945298c761f842944723942e16e2390c00503191c6e04480fc80e70c1c14c80730525) (ReplayFast.packedGroup 6 0x199a2efcb99096a12c2287cb990a8a143a2e2ca430d99094637882508b4f2cac3a241d18e8607421b3c367173508b61168b9a8b3b12d4356459b85ea22bc16b454185ea187a255c80f166212aa156c041070502f65ca856d01790a2e183824905a104ce14582ad02650f9e11d880f07cd14f65c788af0ef60fda28dcb8f0ef61bba289cb970e8e2cc42cd450d8bbe2e52285cb9b16d6263c3648c770c5d13ce597841489c32e6c5a687e889931d1c59884c887372b2c1cd44d79732154427044d1835e1382266c8bb0a2512f611d82b489772e6c4048b4d0569124e56d872480eb2e5c0c5833d00e9120605285b48797242c5ca43c3800e2e52176c45b05d90f0615182a507820f0c1e5818a88c3062c134834f01fd0b361598189059a1432224c9830d110f865cb816f07c101160338045085106d60c381b50d49085670b84091c620852216c1830ebe0a4a1f9c1f107e510565cd8b6b13060862208cb99034a15742a084d2876f157426941659c4605921d7c4b9095d08be246880a843b13cc3438a1507bd07366f48deb045e2e3c24d8b91039a08721bfcb9b16961cb21bdc6a104921ce2139c3070492171212dc27304b619421afc2e30466186a00ec019003600740e741eb82da146c275408b892a07aa003c08b000e30a42b681e38376134a045c4b1000d010e29e8042809b232c2d9402985661332003c35f0b6e12e435c808b172e22bc0cf8b9b165e001c0f18219088e14bc11d85d507a61e8c1828177009a0d341ff83b7053a00a2026cb9717362cbc04585b70972078c2978219047622bc0cf844707a60c140bb8487000e15b402688af0d721e8c00283b100510d7e02a820301b50a765cb88f9085900a60148627070e0e14208835e80531ae44578b970a560a74014435f8aa2187214ec37f158e06da0f1c8af0d722e6c1f5898303c61e8c2438b970ada06ec2c3829c809b01341af429d853a18721b8c1350d210d9e17e821886bf0eec0c5809d1031068e1d881a2868f260c382431b94521d9c506429d8d7222bc2ce841108c1067e564819e846b0aa427a42118cf61a42060c0c1030d08362f884bf031906de5cb87431556100a0d1c34d0759059e2fb87da811715b45cd8c5f03460fac0b381b701160fa43fa836509a62e5c2a885f90c7e17541068b9709722cbc25d88af000e1ae43d1861d01da065420880290c4e0e1c134830502ee08ca106c235041906de0d1856d0c6a0d8c0db81f082cf2e6c2378166841b015410141a397362dac247845701b5048e0f3890b0179023e5cb8595099212ec18d407d897a0622014c8af0901001e2b68007092a015404785b700fa00a42b6849500aa023c2db807d17362dac62f8449172e0d7c1b8820d075e0d1c1ac84d106ce06dc269837b08c20fac20a863f02f500a62498b970fde125402a856d014a0c4c101812303460354035806f053a084401483ba8927015425b80d50405112625b8519101a11220dfcb9b101e2dac15e40078b6e15b400384d70376134a08dc18b01020a0a065c3bb0505014e2438055014a0c4c06a812c800f06fc24385b709722e6c1058b97165e142c003811b037e16dc2498b970f1e01f40bd8052800f22bc35c87a3085a2aac55287f70b2a04d4340859f082214ac50e8a1b0196001c1f58460800f0eac19288c5000e0d7c4d6404d80320132249c7f1173506fe2db807d17362dac24984b70a3206fc0f8844889272e6c5b38b6116d6121c2db84b904162e5c3328b2f09262e6c5b580c50abd124e45786b9064e1ff42d3852b143e286c61f835f0196118419583eb118a001c4d643738ba2124a08dcb9b103616dc03e84b90416128c5b58b6116ce0dcc35c811b0a3206ea08dc8af1736206c5cb8665023618fc19387510c890dce5cd87f103c618fc1f48b970fea14621b8c37306e2134c402846090331fbc2cc878f047616d240bcb9b101e204659a822c8fef2e5c3fb866480870eec021818a846b05ec06a413d827604f20adc23502b520360df81f09017061c11b815a80a701640298186900b0fa43fa46f5915e1bd2364cb9b10361b22400c7670d1514ee0dd853a843b08740c5416796d6059a33ecb9b12f619f2026c18b04d201341d747f5837e1fd23ffcfd704b10446312852b022218e23fec5a7064e1a0434847518c4614aa021c0890085025e0d28750811f023c04b83ae8ff72b2c265453d854614f23fcc04d0cff0edc33f47f78d8a22bc2ce87a30b29068e0df81b7030e03540d14449891e11223fac1b7030d14f60b6839c80a7014c29e47f3890e118a3f8c98307d6078a116c22d18f208623f7cb9b1486128a10bce41042d0186030818a827b04f40c546cb97362dac36541dd83ba2e623f6cf0b08a111d63b18475078d090e06d830b048507865c78547171e0b840f0465f971e0bc432f41e182de07823e7cb951dd211dc3e747eb84d610323f4c81b095d1f9e04a81868fb312d4270477985c2178c32842479de21eca111c24704451b4e3bc859486fb1b4c1be47d79eae094223ec47d04a10ba60d682e88f631b5477a47a99eb209421e7c681079d1c1659787048ef31a044e789b482ab1d7c0aa425396961de2118c23104a51e1e3aa8a988f0b0c4c052848b0f351e0e33d89aa8eef040411546eb9e161d72206c4670dd5066620681988de714cc37947059486)) (q (ReplayFast.packedGroup 6 0x12dc39a43dd8a8a092c1ee864b072d1686052830700a204b22a6c487014a01442dd44118ada14ea144c23305c61d440758289093e205a189cb9111961dec0a141c18622232c168402d838a00b2012c495060e0a14012408b80ae022a0d2c2a5019a070206acb97095a13b2029c31317321b5c0038b8f17360fac029881b0349014e2d0861917321b5c0038b8f07d20f943fa856d17360fac5b58c5f06ca0d8c1b984d308222e5c2a68b2f0bf21c14240817b0e06035402980af05ed069631f81a5172d18665cc86d7000e2e3c1f28033046d16865cc86d7000e2e3c1f483e507d600cc0c3822f02f61e3c5cb4571953215c430c422984521f143a686ff045500e601c85a08fc30e341c58748877b2e541a683bc83372b4c563819a886f173c45784368907120c2fb419d833a27544e9818c892f08ac3dc40fd892e03f2315c2a909e9018e35f806289d71d0c31544e589ca304427547cd9c460e2c7158216820304043e2874d0dfe1dda0ecc39503b11d76786875c8ec33c343b044519e1a114236acf0b0ec115e636a85788f031b5477b46538ca615e20efc1df1c39002e0ef800a818f031c70d4435818e38721e2c0c7001504ae0958434845308a41e240f7845203da080c10107890dbe1b78b90838f1dec0e3426b81aa09aa39dc5a90fe51ce639c8b98828b12e40a2468f8f021a3a2e1c5c3173502fe05f87cc81931d9c06446b396d61aca083ca53020d1cbe052827a8afb15f45c841a5834a2e622e2c5c5173513ce2798b9a895712ac5cd43598e5e2e62187c30f06b112062ea8480895312e42544739837609ba2d2ca4309750b0e32284e083b315bc3f081d8849b0f942d240b99c460e2c39c4029900602e43c0873b005105961268164828b12b40a282c281230cf404883848fcf2e4456d83cc828b051412941078eb61962082c105020d1f663ec8b9488eb2e4456d852903da06320b2c47502c9071e56d88c7038d03660d480d88407015410147cf8416083a061c0c30c01180e3e786030f850ef65ca83bd075909ae0f887e683fb037436282d080272dac30f8b98801b004c006826b03f91e265cd88090c5e18fa249c75f0925117e3e187890ee6117a37ac97b0acd06960d2872e8cc71b1433146cb973606fc63c86ca8d1f208446586f48afb14a462583cc8a0b35946b1868f0e3210c2041c68701061ba2093c48b024d0c5e7a689db1e9d0a4e2828292821b3ba45ca84770af903f618b810c806f04c401b80fc8e37122c1f28456825f04bc38d4225807a153c23782248a4316fc29047ef972a0d4c25945b191a616c23f4cb911baa126c3df47e1842a1f221fcc6c50f310e6e1cd83f88d4f1a9c5c847db85fa0132396cdc10e591c1625c85d506a90f0e2ea870482cf1f743aa80f501da059c1478adb078515ee5c786230c7115e62bc857b0ee63bd23ecc0550ada12ca3e6cb951462241c3b384fe845708a411547cb8d1e14943e584388f7f377c3e24211942a1afc108476d85e605cc3b6478787d6263c2dc42978b6a0a5a194c13506510bee17d830917491d4611982e305ad1d162458736838307041dd473f8fc213ea39cce2f1c85059e3bd81668e5b383c1c58390812f025c5cc472592560d9a04bc56d012d1c165a68714863f2aac3aa831e8397290c0e544f789ee2e42378c1dd07591bbe2b68586850f05b4143444980e20792030c20b06820cf422480608d9b0fd411645c38566170a199c3330e7d1aae3558b988d931d9c51484fe87c32e5c19b83e0865b0cdc196434f8042008c5ca8269069e158c07f4519973206ec28c463b81b6080231ac2330b2518be4c183eb0f6d185e5c886370fc20a3a2b8cabd0f0d03260c48905019112160c18714879f028436f4359892e1212156c2e10f9909ce2ae856b1749071e3af816681b3061c24680d882a30fac31f410f972a12541ac857081f7263c5148a1517321b0c4958a0d16d603ec5c880db0c0103ee5cc80fb0a9e19d45c740fb82a22e5c320892b1452242c56d896509fe0ee43618a15169603ec4958a290d86263c50a8a0d16d61df45c7823302d503ee07d8041021e0e141058b2f038e188c30b8b8e838f25ec52186d30ccd0546320892b1452242c56d896509fe1b0c4c78a15141a2dac5cc8b4b031e151429a863504a6081c0a88145055a071c3be84d10cca2e3c25b86a104e50ab64b284ff077203ec1568041021e119c1c2818d04160f3a1b4c62f06d10a5614a8292855b13fc4b280fb07720ab2254c23b095118d649584b904de1ca40dd8b8f1722190433945c3969618d462c84a88b5f0c4418585ae83a7060c3af81d289cf12e452185c3172d130e5cc8097000e2e3a056cb9909860d8a054c0a9015a139a18ec989063905860f3890b02c118b602086ec8aff1224086412b8afe04ac5c741eb972e18ec60881ea86df1dec0f6836f0c591a960f887be8243015c32183070241077e0ef8de9018e07546e18dc117f237aa09ec713027904460888b8e805302d40144541915e1502264c4c9172d13362668b8e8347068c5ca408b81162e520f1c1e3173107ae0f58b96809b1ae40264097812e2e62344c7f9172919963ec8b988a7303c429c435586aa2e6a0adc4b702b5067e45e819e8c6b1b345cd462f8046007c0e644258ba610920fbc18303ee1472313c0a50dbd186e2ca818d1206) (ReplayFast.packedGroup 6 0x22a4258810b0e521a14182823304fa164c0c18193101e082434288a907b2173c03e83f1024a187426282e682170c045cd880f05c61d1c104862f173206ec5218b31115212c443084ef09ae144c264810b112a1982180cb8f0e510bee4c1868a85df15ac07942e78c4a1bb2154c7c30552180a171c4b1172d0b762a2853a85ab12c42ef84b7059e1a920e6c5f1097e0732030cf390a6e01847a2407f9e7216142c08f4506ba3c9403f40618daa01843b042d19aca1c7c6b142cf814a122c24e42c79aca358c292871f087d0aa66a782a8858b122c22e412b9dce04ac5ca42c1807a154c19b838085631c4c09642a98a0a0e42145cedd1de2180a144ce39055238da011c0230042100200dc01900361002141ced300fd073639081cc84ef2e6c5a5873084eb117c796403380661a92138c27d030618d2124c2491731005e00b87ea84c31f0c3b0424b88021f0a03fcedb00fd04de3de838c80fb2e3c09b807c849315b4261423f88ae036a03fc78100fd08761e8840c83eb119c2a141c19736290c25541b58baa0e9c1ff416d803215d2095c12b0ec63b4c2348369007d03365cb80cd01a902d605a80b7086d05a60b4844882cf388c1c5844e829f0e2c3a4414b89720dfa0a1c3a91e723d0209fc311118e0a62099cedd08a504765a6830081f32d34249409581a608fc04a40f38ba20c3a077c7a70ead032e0a58477172902763f6806108a1020e11487e91b8500e6237803881030474259407f8dd61d74030c7731de101362a2804c80bf07742654025804a05045c74031813a16fc1588298805b26243c140258a8a00941cb80db00be156c018802c80bf151401284ca8063174418485690afd00b624385a908ae1cec12584591736191c119802d0a8a00942088b91006216a40128353082500c6325819100fe1a1c01882c105be098413882750996017c15986c305cd017e05185770b7e10b414c8b4d0df2148c338821d09c900c611981c30ec900b62a2802501b600b439d8396805b00942a28397006222bc243802d014a16ec02b830701b61b7c3a28a1f1736092c3238545004a10445c885a9059e115c24f87330d660cb4325819100fe1a1c02f83f90dd2188c0208719056601340c5819700e6054c2e980610b2d01361d8833d070900c601683070a9a036c3a28b9b0c8e1514012848708e603ac079807f07aa07c40c38333099615a42ad8133051100b62378545004a10445c88a1f1736092c06d8487015222bc35c802d0b52115c0188353082500c6325807f01061a1c0188a510a6a0132018c6b9115e232c3bd81f50caa1e62016c545072e009624384b5096e1a84012808100fe192c246802d143e00c402885a109e203bc3898041064102a635c859e80630c1c25a84b70d42020403f864b064500b628c8b91096a12dc35082f7010201fc246864b0a8a00c43bd82d509a6032c50a84b5096e1a8417b80250d76020403f848d005a2e6c12586470a8a08cc17282df027e0ec407c80a90d8104fe1c4833d015100c625a808100fe192c5c884b70d420bdc246802d004a2e6c12586470a8a121c09f80570c860b1c27880310082285435d85c1046602a43b5838905ca0b7c07c8364827f08cc5cd824b096a12dc3508025010201fc325848d05ee28545c883750dba00b43238545038204fc24684b50c9618c4018839306c904fe35d859f02860014054869f071217041da83b30ed60eec172876d05f602942df829681f30ed41dd85690bae16fc2d6828302da13540c5843b0589032e3188393006102a626e84d90ace032a040c4b5096e1a8404082f7142a12dc25a86a101021fcc0f8873b0d0e00942a280a905ea0b8c1778041070613c41c98364815312d425b86a101021cec11984a4810308cc18380f9090e12d425b86a1004a287c3438b9b0496191c25684b90b36020450f86870d42166c177804107d216a40f881b505a20b742788b9111961dec02b837504c21db2040c4570d76167c374804d0b9a0b4416b8b91035e14b432580a30102053c2ea8b4d04c20a62040cb91026a17dc37d8475051e065c02b838f010209a2026c4570d0e191c003849f1722013434788cb0ef6208c4008061026a0c4c0cb816703ba0dd402b864b071e0204134406182b22bb40a74025896a12dc35084b9090e15341838249091a07c403f8457004a06fc13b82d6804b0c1c25a84b70d421534124848703e2118c3a2848d00fe03ac2cd80af143e1a1c05285bb00ae115c012820317222e6c1258647095a12e42a2828b035e14b41b98061060e0dcc03f805f0d0e2e440528b9b090e09c417282df04ea0984367813f15b22b6c05485d50b7e1a8c1de818b032e147c0a781530e320c642c9861100e2138a054cb91014a121c14c8b4d06321c7c38c814f172217dc0c6828f032e21240c585f9015104fe03f826100be2e445cd876d0a3a04fc3f285d50b7e2a7c35187ad076a138a09fc299169a21240aa83fb0bee282c38c808280c30b5c359873307f219e4041804108da04fc308838509ba136414380608517115c1248b91060e02945cd828b05ba0dd43bd849f0d6609843b68299110a165a0a9c18d0bee18942ff871f09f5053e0a9814f136102a61a680a9085d0c665a68b910d22282c3618a0907f614bc3e088491072212c5968b290f3e0a3c18c85f713b213f2125c3dd0496)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc1f9409392162d2c37e8aa28007000c0a08b988007000c0378a4317222e540fa8233165e2e3c5cc829d0196024c05140cb971e2e6411980db060e0f8c31d87a50b3606bc0e283f70686290c56d8b2f142a02943c9830704660354245878f0b521e6a049cb91172a190c56d8983142a1aec3c7859f0bee1e9438a81af03ed000e5cc81410466000c0d787a480072e445ca806f1732024c3218b8f15b608cc20e80030147036c1f187a5038a0d0a001cb91172a07d40378b9901263c947738b8f071639347078d3b0106385c7118e2b0e9237546e0822b0936059c1458f2d1dba3f5c1d18fb701ee031c10a87c90f6208cc0ec830d068a260c50a86bb0f1e3b4c2cf867d00fe032c79c806108d23d04298847d04ae0b9c372824f00e6000a049cb8f15b608cc06d830707c618ec3d2859b035e07141fb8343060e036c11980a504a61e3c039869280df01bc5cc4045860e08cc2e9848b0e6e035405281f1008a024c1dd829f02f20b2a050c2390d521da42c8830903f63f1c7e482310a4e2af40c98003061d01be0a0806e80eb0af47d38b971e820b0c06683091e9a3d3c2f6847a80df2e445ca807515b60d3450a8b971a7603dc70780c7010639340ec82150f920c340fa8f25068a385c6ea8b8f1b82126c33a822b0fc201bc32186bb01760cdc2cf8167014210742fe81af0b920c44191819101c2123435540a19dba3b9c7788603172a3f5c56d8643017628c435d82831f6e28544c180cb1da611a4050810712162d2c0c480d10cf61a5c30585dc81433cb429982c31f4e2e5c79c807f0a6211f419082410672098c2f6824e80df07d47928dd51a7637041158e4d17222e3c24d8e0f0142059c0418e170fc23b747738ef10c063cb41a68075172a029418382330716388c6a780f7018e08543e482830f622b6c7db8fa7172e0764186834501b61e9416b859b035e0b7c172848b01aa1d142d485430242119420e8fd701462e5456d8a151306041c485806f01a219ec108871902ad028e79c80610f36042c7a085d105a20db4181832081432e3c5c88b9500ea2b6c3af834d0cea0b745cb80db014606bc2be8fd7091607d47928d3b01ee383c0638083042a39343e48e17093637546e0822b0fc20a0c0ec830d068a049479c82bd1f4e3b9c05082411a9e3edc06a80a5087e10cc090830102e610743eb88531e82018c796811d051624041a9412585b60baa085cf2d1a9e3e9c5cb8e0f1e72018415e8f410482042c7e484330a4a0e2c0928abd1f8d04961d0812b0fae0592085c2bd0482353c19083010fae10fc29282890605028e183832280eb2e5c25685fb172e12b41a68b9517222e3c03a80a3066e2e52051c5450216132c56d8b9104662e5433a8b9706ae192c0c880a317222e5432180bb07ae07ac0c44075972e12b403a82330a8a1cbc06a812483d70c4415d4165865a098a06ac30701b6189a066c6a91f4e160c34a824104c501d60fa8b8f172a0d3450a898300e902866a78d3b0bb209c47a08f2d02ca0a2a03acb970a8a12b45c880db06ae122c08584d109962b6c0e281c30b52192c2be85590ac2178c13585430142103c23684650d0e0334105840b13620fd40f58075079e0c4417f86830aee10f414885bd0851033606d8b9701aa033428a83ce82cb0b1c0b24353887205921a6c0db04660f8c3d281c506871c6c3524253942a260c5218b2f04a6298c369433d96be2d945d3417f860e08cc0bf42c59f4a0c0212fc3110b3507d61e881f48373119c162417f8ca20c8c14281b902fe097c14f43039da600fa162c3d1058906ce18181b285bb207c17c8907023905c61708170823b0acc56d811c84c73e9c5cb8fab05ba17d412c819304c608c219bcb910ebe2b6c32188d305e506ce1b08188810703dc0414031886200c40d942938a020a4a197c19304610c665cc853f076d086e18c8228813b086c04e432d8a62093a190c2bd0a6209043d483008633184c3df42e78b220b9a189c1930461098e131859105aa0c547db430f8d2a09647d585f4859f3eac167430d9da6194a184c2390d520c062c6876905cf07ec7e7823104b2064a127cf57049d0b8e1a1858e85bb0d0c7e042d58cda163a167c66d1f810b0e7a38f5c857b3d142c242719e8a3d72136c3c50add002e005856e84cf0e542b741fba002099a0d2d0010a95064e800832e824b06945cb40bf80220b3a05dc0bb017d018e4c2806281fb174407e410b8c2a2e6205ac4ad0aca0b7203ec3450b0501be3648b9480d712e41b14033942a198a014c1250db62e6c59a880f00fa12e4455868500522e5c019874704fa18bc59a8789095e08cc2404033824a2e6c59a880f00fa2e3c25c80db0e3600cc283806b00de0f0c257402982161a145cc812517362cd403e84b90376036c61484b703261ae415e845905ee170405a846d008200a418281fb0d0a02d42e088ab166a203c4c489870c8a145c138869883f71c1430381fb0912042c5cd8b3500fa1c1430383850466029413641fb86ca0c341c2823308ae0f040f8859303f613c215ec1931732036c34288ab03762e3c0b7845905c21922136c3c10b6900a659a80290585064e5cc82d5024b2e6c40786ca82170f440fa40d1972a13e4634826c80fb01f4068855f17362dac40782e314860af203ecb9903760b8c18084d71736290c598880f0e8e) (ReplayFast.packedGroup 6 0x36c5cc81e3096e1bdc2ae856b05be0b9433c80bf04e615dc0f8860e81a312e425140cd80ce12c45cb40cb80ce02cc5cb8b6b173212c425b8067017e1f1a059cb990dae019a058c04f0ced028679c85d880b70b7c02d409d88c22e52049cb9500ce14645cb409181b60682029c0530b7100864d2802080ff031c13640758ef606bc19140658d860192037c0db091e0d22034c25f0c2d019e5cc8003004a2e5a032c6bf056501862d487a480bb08cc18381a680b70b9430840239baa01745c840218682119c4d3879c803f0c1c119801f00421c1c5f780ee80371e5c0c640058c9602940bf400397362e4400180a5172a122c00288c700362e640a0401b971e019c06d8120800b008c0018005171e2e443bd801b172a2b6c03740239732050200dcd3b1c1e2e540018b991c460e2c002806504763b9c6ea8b9115b63b4c76d80a51de202445c78dc109361dec02d82a90f861a9c011801b07761b3a02dc00300b62e445ca8adb000a317c33e80910a7a2e3c457819f012601d47b18d3b1c1e2e64711838b00ca3b4c76d8ee70106385c07b80c7042a1f343d8826d048a0c3404e807f1e720e8c7db8fd700c21aa412b858d03f6088c0c982591f9e1b9403481f481272e3c5c8831707fa0e8428d8ac706dd02465cc814080eb155c33a82fc80cb020c70b8e2b1baa2e44109814100bb2e3c6e0849b092d016e5c88b9500060014410807514a2208c2d58adb18be2c4402e80910476221402d405d80ea2e5c5cc8545172a000c0028b9115b6101c0378b9100ba126c5ca800300ea00144118d3b01ee383c0638083042a09b470b87cd048a0c347118e2b07163f5c6ea82b30cea0874792834500ca2e640a040659b8208ac3dc821300c901d65ca8003000a317c411882100ea25ec0488b9115b608ec0498b990281024e5c7877b110a016a048c6c5142a0c6a03acb9500062e4456d800500ba1dec0378b91000601743bd849b172a122c00288211046317c69d80f71c1e031c041821504da385c3e68245061a388c715838b1fae3b9c6ea8ed30ea601d45cc814080eb370411587b90426027431d80650d8a285433a80cb0ece0624483821f110a036c39b84750d021c64348406f8476221404940659dce3b4c76d8ef11f6e2e443bd80a509163ce45ca8adb04763d8c037821d1e4a221406d8307024201d43b68f2d054a0a8c125405d97322e3c0a04005800a290c5cc8003172e2e4402e8b8f000a12e435580a11722000c465800514a2294c5cc8b9509162e5c02e8b8f09721aac0488065111d028605885a90f6d019636681c30466036c2d480d50e8a071416482870686019433a818b03120ccc0c8864a81230fac4c1823e80bb2e640a04005800a01740508b8f0ba62e540018b9115b60242058c6c516d616ca050cb99028101760028b9500062e4456d80a109e601745cc814080bb2e3c3bd80db0a0e17e42ea805c81432e5400180a1172219640c1837f01b60294245845708320a5418340a19f4e2e5c5c88b9515b63edc0028d3b01ee383c0638083042a09b470b87cd048a0c347118e2b07163f5c0018ee71baa3ce40598b6b1ec602c45c78dc109361dec29481ed04560e843dc82130f62027403785810bb20c2405084331e82006c769821d1db63c9412340b397222e5456d8005000602bc0488b8f17320502058cb99028102465c8877b00bb08cc02e40058006223c0028b2f043218ea002c003000a223a039c28b1e5901be141821d1e4900165c88003015e0fec0028b4b062202945cc8b97095a124424588cb0466036c397867900de0354140879b05420d442d48425094e02c40594005862202bc052829503062e645ca8003172e122c0668b9118aa232c32c8adb111a21ec11980db028201cc06a828107fe04845c780050a3a1f740c686810e3218b42a28090819b000c5c888cb1732223443d80db02822e3c312852b0e3e1d12057c5d507f5024e2e9805d81b62e4424580a500ba1c52037c2330ba6035403983fe80bb060c090839880b7036c5c8848b014a1edc0908419090a0e62001c003173101167eb864f0589000e00181ad04661e92001cb8f172a000c19b804500de2e54001805b171e2e4402e80db0e361edc2d4841b083205fa022cb91172a01bc5c7800300b6011402e406797222b6c3af82f280bb18ec06d80f909162d3448384570bf216a440f82dd0646172432085ae80b72e3c0378b9100062e5431d805a808b0c1c051804480b719d42ab82f90c7d000e06d830707c6028c3e38b9100de036c5c7800304660c1c2cd87a5035e0fdc50a8a0b13f6281c02d859f0199016e0018a0713f628545c8806f01b62e3c11983070b361e940d783f703ea2e5431d8b2f012608cc06d830705ae0b7c5c887a5035e028c1f18b95008a122c052862703e2049c2f4812108c61e6c057805b15b6107427f85d500ba072c0b08149031a019c38c8146819b2e445ca864315b6107419f844081271e4456d8a430eaa024a065c9831001000e0378003165e18ec0eb40ad838602b2022c0db07c60112001cb990282000c5cc40a3838a03841914003800608cc06d83e30f4a07141a14003972a01bc0fa800317222e3c11980db060e0f8c3d282d70b3606bc0e282df07ee12441838a15130608cc5978adb148602942e9827b07ae0a4c2168295054e132c049851107da)) (q (ReplayFast.packedGroup 6 0x7c01a8a1517362cd4342898302b226bc09f805d006619d40318092815300840018a43165e03342ab81df171e19d41858b990376042c06980d7091a1ab2053c32304b60b6406980d704f212342744093860e22ec01a8b9b166a1a145cc80db012601d40dd85a90a86122c06d86751736260c50a8adb0466035405283070e8a1e6c09085d5083a07ec0a982b30e32107c50584468127036c5cc8b9b04de06fc183832280c72e6c59a84bb03fa0aca019cb990a8a2e3c0d581ad05c205bc0ed8041006619443bc825d07c100d65cd8b351732036c31d87b70b5209bc2b984af0baa2d3411984a7014a0c1c1328298803f2e6409f854515b62e6c32180a90c8604fc56d8b9b0d0a2cd405a8a151306092c35d8009017605644d78b5f043222ec15f8675033e1a440b281890e02007c3a08755006a018c0fb823304fa11e405380cb0b6a1ce404940b595b6081c05a8b9b057e22ec59a868501b61dec35c845902da191401481eb03d902d61198b9900c21eda054c0210006290c59781bb015202ec018854909a612dc0f9820503c219d4350810a81532e640dd8b9b1486190c2a28adb016a037c01883190a92134c25b81ff0ad6081435082f708b20c8c232846d015207bc5a68155038d042e5cd810b064507be119878c806300c45cc40df973206ec2a28b8f035607840f981ef0e7a005406f82ac84332e642a28b8f035a0b840b781e10c921b8441988310e1604d401a87710431081e5cc813f0a8a2e3c0d581ad05c205bc10386650bc6193a103cb99171e06b434288ab01b61164324413f972e017400180cd03be2e3c33a8b9b172e2cbc5218b990aae06ec5cd80db0dae042e3068414819b0c2c5cc81bb17362cbc5218adb03be122c06d86d70c76057c18c8b8f015601d42708355014a11b42ea812104660bbc381813e80bb2e6c5978a430d0a042c0df80cd02ee08cc052830700ba2e3c33a824682171a145cd8b2f1732077c06d863b0f6e2e3c2d487890ae6042c2fc8233014a0c1c10342478e02042c10382b480bb01745cc42078baa0a620efc141173102c616780b08397285410341a58396069419740b183be091c7db83150161094e2ce8b9880132d24004424785c6091a0efc6e50b22069c1188193039b072c0e681df0bd5092e5cd8b3513060bec116892b12521c02123c1a703960c4a11fc3bf04732e54025867e83c71dd40f1818c80ff2e5c5cc81bb0dde01fc2db42238ed2072a0efc3a31f4d002e00581d783ae077a0a7c137029d087e31087a0820b03940828152843704143bf42198eaa13d2103c6c302d902fe77387b5017d080e5cb8a150ffa100a099c13304e9067e35d837082ff05fc2f3819e83fb28543428985135e056445d8685100e07ec3a0885f106907ee50a86bf05da0842039cee700e507de35a8815063907b60ac86e283d7107461c81ec83d30c4404340bf9da602fa0e8cb8f0bee07440c641e391f227742aa41258c4a04920ebc0f70436020a0e6cfd10ffd06967e781a483973f3c3ff41b99dba1e020d3cfd703f5067e22882bc83330d1415e41818fda160a0bfc4510b0502fe22f8760814308cc050408f8ac6023a007c00f017d005e008801682f31b0c3374177967e260430241739392289450d8198827f04fc14b40c9960e2054409870111ee0322002c3350009007e404885f0bdd006600c801e801b037c00640878b360fda015cb99010e0cd401540478a9e05c436c8046824b18dc092416d8c4617020b2c7df0fc6120a056c0a50ba61d2c2c483e90057158c24a864b015a134c142818700a200ac1bc8376800b174c043800482c32dac10e41578646035c3bc414b8c4a0ca2032cb9b00ca12ea0a4cb9b14861aba0a3c0db069103f62b480fc82572e6c5a58a43165e25ec1aa41258e1a0ee439f411d9736260c59a84e7095d042e45d874704f903e618581fc819b2e6c59885a481970c140c040b381ba1aec10140b187462e5a057c0dd0d721732050c2e101b61292049c5d506d502463aa861f1721023e0ee856d09ed01fe25c808e80cf383c36b8022809f0bd44578650804300845cd4035826a2adc066402180ce2e5c0658020806312d4355402180ce02440338035173206ec5c78b97009e0ae4059830506461ae43d185a305ca0b7c2a281e30ad615740ee84b1097208cc05885191dce3b4c69d80f71c1e031c05c8dc10452385c3e6875300fe07a43298e231c563f5c1c58fb701263e9c22c80a1088602a44c1837d06b600c449589290fda0d9c17e87db004202bc0a58dd71e4a3ce411586eb0b02176412083010fae3d0479687c31de23b6c10987b902da0732058cb9700ce02cc5c785191dce3b4c01a8d3b01ee383c06380b91b8208a470b87cd0ea601fc0f4865301263e9c25884b9173215042a28fd703c6013c18281bb03ba15742b585a306460b7c17286b916d61e8c050cf6304663edc22c844303720bdc0548f2508ca0d6c01883450e061bac2c9858303060c2410380a0806b2e6403380350e72128c085404f97321934258403597322e5c03380b301f212dc25a86a108b2042c5b5830506860294027848b01620ac401a410b8dae019a058c1bb01620d0a07ccb970a8a1522077c305046605da070c305014503461428600819b182409a40cb896212b45cc40b3972e019c05980cb019a0344119865d0616) (ReplayFast.packedGroup 6 0x18742ca866b00fe1544624808f0122375476984f50ff601541b5822b0ca602147db8ee9029e0a0c2f9807d0f661c7412080930fae14cc3468487009e059a018c3f70af618742ca866b00fe3b4c17c8551011e1d546ea865300aa0dac1158fb7029e059c14181330d1a01f438e8030809f20dc0fc4011847600440008015035e040c2e48053012e084433d80630212013c3cc40a1971e003c5cd8b2f0d6208ec5c881bb06b201fc07c809f0486044204fc1bb009d000e0058002813314241dc850c812f2e5c0db808f0b0d02562ca85f7031a1d54315406d971e2e4403a8b9103d2185a034c00712ee01a4335406b89ae161c25c808e801f038c007406980d2039403540538d8e014a02acb9909961304036402582022e446ea849b00a900865b580c2802f1dec3c5865e8027002c010400f800e25dc50a800b0042003607680f10035002e5cc80130016003c5cc800d002d002e36b800a8027001c5cd812b172e25ec5a5880f166a0ebc258800b043a003e00381f5142a00945ca8b991736004c0078b4b0dea2cd45b58b970a8a002c39c84bd060a06ec053406b81ce052a031c61b000d009603180250492002a012c063000e2e6c5a5816103822e5c0128b9880c72e640fa86d7001501863da847704c1017e3da84770f65016e237805a80bb05d414d405b8b52150a018c2410a6600c202ac777029d014e5cc856306c5004e5cd8983002603ec02a40338e3a050c16140318fae024a009cb9b13062042005cb9100a62854003897717362cd4342815900162e3c04b805b17320c1c2a282bf1176159c0198013038a00c41558197099a010434f838504d2026402e805f091a113404a405d80ba107402b825480b72854003897717362cd429c868502b2002c5c781cb00c608cc5cc80970a8a17dc45d856716962e544858a2915b6003c052821b05561d543a0814509da15c455e823504f5015640a85c280a72e640298b970026070c0e287c680a72e6c0038b990d6204ac06d857307c607143e34049973206b40504031860e039407180e7020a116c0cf80dd0faa0124000809f0a1d004e5cc86ab0062004a00bc01701b6192c009401f8746024a009cb9b000e2e64137857304ed003e0038b9b01f625ec59a85c501920522005c1411731001e0fa8007172a002c1248007172a12545cc800b0fb2079c02a856d0fde043c5cd81bb0616003c5a681d30156018401080530c0201ac0688157142a2d945af80dd153608f45c7804f0ff9003e005830b1732001c5ca8495067615b45cd80f30026003c0054013971e02a40098b9b130628540058007172a02cc052830b173206ec24a80550ada1fbc0d1833b166a1a1445d85c1135e0564348845b008204a40c68677032e09a409e813b025a034c117801e8027008411986790146016c009406594ca297c263406197362d3459a8809015a285408e806500c22e3a056cb99000e2e545cd85b90b5218ec13784ae81572e6c5a68007172a02ac5cd8b35101218ec11640ab8042109c1d583eb0b71002e0058007172a2e6401240a9800e2e545cc82330051002e5cb80a900162e6c1a38b911486133c4c1863f04762d340038b9517362e6407e830700462e3c5af8b65142a290c24a80db0f4a282c2cd82d70b521ff416f82e5079219a423285210b15008e17081ad0ca1002e69d80831baa075c204800b0716388c5c880a90156025c70785c7042e0914003810d172e08cc18383a31f4a3c945cc8b9508ee3ba479c80db03be166c03a802307ee084c76982830be606643d98f4104e209040568fb701261f5c21f83a1047203540ee81ea812f2e6c4c18a15172e2cbc521868502ee22ec04b82bf0e8e072c4d78b6516be06243ea82030e02084456382b5041205f40a6832481572e640a08b8e815302a45cd8b97165e290c0038b95173216e431d815109c208ec01440a9814a2e6c5cb8b2f1486001c5ca849517320fbc2dc80db060e18ec23285a901fa08cc19184a70cf20d5416f85770d7a17541de823e81472e640038b950ada1a242138487034606d201acb9902b606ec01a40979736290c0bb81cb0f5d024e3b482d50349003e00380971729001e5cc800f004a001a030c16d00c501765c881eb033d00b65978b8f0cf600b43dd815914da1c9a019cb990a8a06bc2688075006300c425b8284805301842dc4007801e00a406d849517362e5c5218b2f000e08040ef8b9106aa2e3c56d80a50baa08cc1838121085a0bcc44788850b3100a60fa8b990dae00a45c88adb060e02941198b9703be2e3c5cd8b2f001e12545cc80db0c761e942f484590242166c03a85a9073e0fdc20e81e3085500a65c8864315b62e6c5cb8a43165e077c5c7829d001e2e441838233171e2e6406d87a507c6028c2cd80750b521f1c20e83f707921aec3e8400781b62e6400381a1171d007e35d8b9717322cbc50a859f00fe15043d1400f9732007c5c8800f004200a436b400f9736003c02e881b169a00ca02ec01f17221b5c5cc403581c200c41bd4033973618ec2fc400f803e2e645c88233001e00840148758801f007c5c88035173608cc33c805d16d6260c019878f01aa003c3c2817b03e101765cc82ef0376036c0af874f015611b416f8319174900d600f8b9104661d645cc403397362dac5218983165e155c39282fa803f07d45cd813f0152))) (q (q (ReplayFast.packedGroup 6 0x11c3548fb70942011200ac0090466388c0058b991a7605ac0334009801200545ca85b9173200dc03c8057001201e401183eb173200dc00a8b95000e004c61083d102a20bdc20b83e90b52014c11d803d007e287c169800d006202dc02a804300262e640038aab0e8601ac3148b9a80870a4402186d71731010e5c8875f009a18dc2fb86f108f100c617a80130d6e00fc5cc8015172a010c202818f0102087c5c8856d0061015e5c7823302e100c639e807e80472e6401b831111a6172c19140158002001a004c0090002001a004c013000e142c0048b990dae2e42004c013000e28b435d80310d3600ec1578b9911a61d7c00a800900e6008c03e82e1171e015c011807d000e240c484807700c6020202bc66715462b4c042870f0e22015c15a844710720194275819c810b022c3844023802600ec00382af17321d7c5ca80730df219a4011407d8026001c285823300760abc5cc875f172a01cc37c82d70cd201f2040c01305ea0b845c785f70efa15ea03ec113022e12ca03bc0071212004c02186b080c7001c51686bb0b6218f403140738026001c35d80150b2a003c0fa40638026018c0248b8e80bb002c7078b991a7601746e08229004204dc1158dd5006e1b5a02ec0370fa50136092809880232e54026834f00210056386801480b31b942c881cd00e500ae07a8743012900960128b8e8047047c04040178332179c03e40119f6e2e5c7d283a30109001600b8f6280032e64009890b02560abc358867d0d3a08ec04481bb1722000c56d8077011a00045cc808903762e440e281c3004619d43e340018002064408c864b138e00a4148801100560162000c013173202240e281c3000201dc009812b173202240dd8b9115b6000c358823b0d3a0abc35b803b121604e402e8aa3155616541488681000a00a43b789c68003062400085570d49023603b8b99002602240dd800317222b6c01181af0d3a1adc24c8a2912ae0fbc0a3841d08e21e4203bc2af002600ec5cc808903762e444858023035e06b41fb88bd0cfa2b6c294818500ee22e419586670d6208ec18883cd030615f40de408981b6004c09583070645008e00986b1047604ac5cc8023171d02162c6822300e50046008801280ef0394071817280e701dc0d3401591a60052006c0e30019018603080be80bf017c039407b83b2043203cc44b08aa057a012cdc1004901de0c9823080e3002c7078d3b01ee031a034c3a30025014e0298b9a80cb0cf45cd400980122e6a031c1b3173501760838b9a80b71e1c5cd4059863e2e6a02bc5a71735015632d8b9a80870be45cd403f903a2e6a01ec81f173500ee5218b9a8073317c5cd402f973200bc01bc0070256004a017c05b0f55009e2998250802f005c1748054802f005c02a8059004e06a417880c517362dac4c1822d00c6206c4108823005e153c237803d025e00dc01e854f00c62e6c05b8a51059a111c5ca85d501820f6c151805c806f0bf40c7818702c600ec038807702ba1c1414d402f80aa082c107402780aa2e6c5b583e5130608b40138687011a00bc02a820b041d00be4d58723058201ec5cb867d0f1e108a013c98300aa0bc406283e7004e0bc4052848b018a11ac01b82b70bc2062c198834b0e0a1b42013c02708de00da013c98300aa009c1128054804f062c2f087cf088a155200bc48b00aa03145cd83f5014a2cbc5cb8983166a00fc02c8069005e015c02a8b9b165e2e5c59a816f00b200fc17883f500ca009c1dd827f0112062c0b782f10a8e2e44160803d002e06a401c81e4805f00bc160816f05e208dc021839d01b204c4146812c80d32e5c02a816f00b200fc1788547014a122c0628b9b16d601945c883111196026c31381270316010c1dd827f01d603a4034824d00a901a60d4816903ca195c03c85d50952179201cc227051d009e5cb8055004e00e2017c1b1019e00ba032c05507a5018e11d822c805b00b4091405580aa001c009812a80ab0b840d682330ca100fe1128012803f3e945cb8fb7003d008601f8b990db600845c8849b171e0122016c56d0795008601f802d00422e6a029cb2f0dcd00fe5cc8049171e126c5c88007002604ac36b402d805a2e4424d8b8f02822e62004cad9001100b60168b988063263c5cd402d87a6001c009867c802b28b431b869b0e1100464bb8049171e00040078a1517362d2c5978a430dce02842fb801104a612d42a281af099600b404787910c4a019437c875b0faa06243198a070ce500460248b8f12ee2e6c59786e7001e02842fb820d0016383c6e081d51a7608a421a8215025639343e481d914862d2c35883a3142a0ea47928001002a3e9400880310d6208ec09582f500a600fc06e830705ad00fe0248b8f1172003c3588b9b1696290c4bb8b2f0dce2d7c5b280a1002217dc106823b0256393423b8a15001634ec00080e5013e015433d803f1a9e036c034403f9c1e37040ea8229086a08543e481d91baa08ac0a7857905a23e945cd83a91e4a2e3c1e381b90dd601f401f8633140e05e201fc18905f21d6c7118ed30fce0e2c01f81331dd20884299871d049e1f5c12080b080ab0f7c34881c9064e04540cd405380922e3c00786b117362d2c5218977165e1b9c05080111f4a17dc106800b1c1e37040ea8d3b045210d410a812b1c9a1f240ec83a308ee28541d48f25002a) (ReplayFast.packedGroup 4 0x560028d4f0016004c5cc8d3b002a2aa455584390042008c6ea80371c9a0f1c0a08dc080472e540038b99000a036c24780bd0842176a00ac0130076001c1578667000e2e64002802d1baa240c5ca8d4f002600ec157800b1a760084011808f0df210e43af8e230029008e0038b99005a240c0f38b95091e0eb41d887cb002200dc726401580921cb2008c0211baa00146a7800b173234ec1e381411b810036130817e800b004c003867d001a00e40028b990dae2e42006c0070d62004a004c0b10e2e0162002c1f5000e0004004838b006e39345ca8b9900261a7402986b7046600ec00a8763000a2e3c00681bb006a150405780970f4604d40c682910a56065420f85550082082c1c380ef04d1003600480371c9a002c1c580150ec600145c780710172017410b800700023ba479287490506017c01987b11c1e099c122810d172a11dc1d481811732004c34e80530d6e08cc01d80db091e1e941838795035e07142cd806d001a1e4437e81d10bee065c047802b0eaa1fec3468639004e010412b8011003e00640e7401f9732002c009803b000e0abc1d2801f0096123426f84db023500160058071017201741c58217000e00047748f25006e39343a4828300be00cc3d88e0f04ce09140868b9508ee0ea40c08b99046601a400282e1035a)) (q (ReplayFast.packedGroup 3 0x2e6401b800500161b5c001806f1c1e01c47268d3b0106076410a87c91a9e008401285791e4a001c0008ee90506005c006834f00b6004c02987cb0022017c0198f630d52095c34686f3001100360038001004600dc0058e0f00e234ec0418215172a0084002801508ee3ba46a78e4d00f61f2401287b10f6a0184006802903ea2e540108b8f000e2e6402d8015091e3ba4009803b055e3c94029800f0d6e1ac450a805f047600cc016801b0dfa065c3aa808f0e8600ac33383a50e56079c02884cb0d1a03fc01383b104ae007a014c00700262e545cc86b1047600a2016c23b171e036c009830700ea021a010c1411731) (ReplayFast.packedGroup 2 0x41af802e80032e640008b91006e1b5a000cb990026001c00680370dae000c2b1848f0042016c5c78005001207d4029800f00021adc3588a150bee0074016801b0dfa07440cb875509d60e6c04e8503009e0062004c021171e036c1838074800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480002010000000000020000000040400000880240008a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480002010000000000020000000040400000880240008a0000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480002010000000000020000000040400000880240008a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 59, 74, 77, 87, 91, 114, 122, 157, 204, 213, 231, 234] 0x480002010000000000020000000040400000880240008a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
