import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c678c7)) (.fork (leaf 0xb215c2a849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19623c45883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbc5712e0)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021842c821) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b62744d81b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac728cd)) (.fork (leaf 0xee19c2b837) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1742d855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a626c49883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcb58f240)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61b435863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8c5)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f43d85d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf617c2e85b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2444788b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c437869) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde19c31847) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17a2ec4e89b)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae35469853)) (.fork (leaf 0xc217c2781f) (leaf 0x107607262))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d439855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb355f2bc)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x20220430841) (leaf 0x148860))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232462889)) (.fork (leaf 0x1b21642b849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7)) (.fork (leaf 0x19a2744688b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc05792f0)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb2362)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xcf597242)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043f879) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x129822)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12222408809)) (.fork (leaf 0x12223c46889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc758730c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce19c23827) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec578ab)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b22644a889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21dc39837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd65a5348)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1b42682d) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11b806)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15224444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12b8a6)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a232463889)) (.fork (leaf 0xc21642b849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11d80a)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd619c31823) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1021e434859) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb035e)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0xc21742a84d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2644a893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a473867)) (.fork (leaf 0x1e61ec39863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcd593242)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac3184b) (leaf 0x1378be))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1da3ac668cb)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1b61742d84b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ce19c31827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c5b8a7)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023c4748b1)) (.fork (leaf 0xf61cc3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635469853)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x13225c4a889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd4da2246)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5563234)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14624c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xee5d5254)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 10 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e334658c3)) (.fork (leaf 0xc21642a849) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x6a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x10716f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11e88c)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c63857)) (.fork (leaf 0x105163) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1de3ac678af)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdedb624c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10215d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2744a815) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd159b244)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb155b2b4)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3545a875)) (.fork (leaf 0x2022043e841) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xea5cd252)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x16224446889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da394628a5)) (.fork (leaf 0x1e61d439863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x120890)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x104169) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x17e2ec5b8b3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10817b) (leaf 0x14585a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x1021842f85d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbe15c27847)) (.fork (leaf 0x1762744d88b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xee1cc33857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd85a9248)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb956b236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x112a23)) (.fork (leaf 0x1922a444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1111c7)) (.fork (leaf 0xb215c2a819) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19626c45883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbd5732e4)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe61ac33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x106a0b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdb5af24a)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1742d84d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13a2540e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61dc39853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x121812)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0x1d61b43584b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b8c7)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe65c5388)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xba16c2981b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e2bc4888f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021c437831) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394568a5)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c4778b1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x144858))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x620bc1682b)) (.fork (leaf 0x10d197) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac658ab)) (.fork (leaf 0xea1cc2a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x123896)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21b43582d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb4561234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14622c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xed5d3254)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d236464889)) (.fork (leaf 0x1b21e42c857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4f01e)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10416f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1be3646b857)) (.fork (leaf 0x101163) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023f44087d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdd5b3364)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1742681d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x122894)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d61ec35863) (leaf 0x138840))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f841) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe95cb252)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x16224447889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133e604be))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc8589310)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a433829) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10317b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c69853)) (.fork (leaf 0x1be17c2781f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x20230440841)) (.fork (leaf 0x1762744d893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc39857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214427811) (leaf 0x124898)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc3584f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb8569236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15226444809) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf0dda256)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1b21842c857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x5)) (.fork (leaf 0x19a2444688b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbf57723a)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe619c31823) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee1cc33863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e42c839) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdc5b1360)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1742a84d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744a893) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xce595242)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646a899)) (.fork (leaf 0xf61bc3582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14620c11803)) (.fork (leaf 0x11218f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc6d8623e)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ce1bc33847) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2ec568ab)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf61ac2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12789e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644b889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21dc39867) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd5da4246)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb6565234)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xeedd63aa)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1b21642a849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181df)) (.fork (leaf 0x10a16f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f23c)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ce1bc34867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822844e891) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdf5b736c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xc217c2b84f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae2644b893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d439855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd1d9c336)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x102145) (leaf 0xb255d2b8)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x20220438861) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xeb5cf252)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3346284d)) (.fork (leaf 0xc21742d84d) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16625449883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61dc39863) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xca58d240)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3686b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba354668c5)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d875) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x128820)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0x1021842e851) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xa213c2684b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd95ab248)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba56d236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x10ea1b)) (.fork (leaf 0x13623445883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c828)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf21642b855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15626c45883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbcd722e2)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb215c2a853)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12589a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e32c6384f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x1a62cc49883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc39863) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcbd9031e)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c678c7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe65c5250)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1b617c2e85b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x640a813024043084)) (.fork (leaf 0x19e2444788b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021c437851) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4581300)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c63897)) (.fork (leaf 0xde19c31827) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ba36c4e89b)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x114a27)) (.fork (leaf 0xfe1ec3583b) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfa1d439835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x123816)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0xae12423843) (leaf 0x11a804)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xecdd2254)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d234464889)) (.fork (leaf 0xf21642b819) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x87)) (.fork (leaf 0x13a2344580d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10116f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc0d7a2f2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1be3646b897)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x110619268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e440879)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac738af)) (.fork (leaf 0xfa1ec3985b) (leaf 0x144681286))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdd5b324a)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1742a81d) (leaf 0x131832))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2744c895) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x140850))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x122814)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be36c6b8d3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043f861) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1298a2)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1b616c2981b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1322240c809)) (.fork (leaf 0x14224447889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc7d8830e)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3ac578ab)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c69893)) (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1b22844c889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x124818)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1da1b42682d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb7d68236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b232463889)) (.fork (leaf 0xc21642b819) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13a2444688b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde19c2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11d88a)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe619c31843) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x17a2744a81d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e434839) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdc5b124a)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0xc21742681d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2644a893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcdd94242)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235464859)) (.fork (leaf 0x1d61bc35863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be36c678cb)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe75c738c)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x10d18f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61dc3a873) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc658523e)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc568ab)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148689510))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12781e)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422644b889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd55a3246)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb5d64234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xee5d53a8)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21642a849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x79072)) (.fork (leaf 0x19a2744680d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x116a2b)) (.fork (leaf 0x108a0f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc2d7e23c)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1a433827) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744c821) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdf5b724c)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ae354698c3)) (.fork (leaf 0x10915d) (leaf 0x106605262))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1422741081d)) (.fork (leaf 0x16e2644b893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd1d9c244)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61ac2582b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb1d5c2b6)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c871) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xeadce252)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x16228448889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61d439853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc9d8c240)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646b899)) (.fork (leaf 0xde1b435863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10a17b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe45c124e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021842e859) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1b62744d88b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0xee1cc33837) (leaf 0x142854))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd8daa248)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb9d6c236)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x11e23445883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19231c62889)) (.fork (leaf 0x1b21642b855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1962ac45883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbdd742e6)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619c31843) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1422744d895) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e43a859) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdbdb024a)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xba16c2681d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xea1541a815)) (.fork (leaf 0x13a2644a893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc31853) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121892)) (leaf 0x1161b1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0xf61bc35863) (leaf 0x13783e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ba36c668cb)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b63346588b)) (.fork (leaf 0x1b61742d853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021c428831) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11f80e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ce1dc33863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de39c578a7)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61cc3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba15429815) (leaf 0xe0dba24c)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469893)) (.fork (leaf 0xbe16c2781f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x117197) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ea1d439835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd45a1246)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb4d62234)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xeddd4254)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b21642b819) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x5d03a)) (.fork (leaf 0x19a2744888d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10616f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11e80c)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b235c63897)) (.fork (leaf 0x103163) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844e899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12681c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c66851)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb0d5a2b2)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043e871) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe9dcc252)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1b616c2581b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x19222424809)) (.fork (leaf 0x14224446889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xea1cc31853) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x120810)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e634c59873)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x10aa13) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xba15426845)) (.fork (leaf 0x1b62744d893) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd7da8248)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb8d6a236)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19226444809) (leaf 0x14a864))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b232462889)) (.fork (leaf 0xf21642b849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x85)) (.fork (leaf 0x15a2744688b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbfd782ee)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe61ac31843) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf61cc35863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdcdb224a)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xba1542681d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xced96242)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2022043f87d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x18620c21803)) (.fork (leaf 0x11518f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc758723e)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ce1bc33827) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac568ab)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422644a889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd5da4346)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6d66234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13224444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12b826)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e3346588b)) (.fork (leaf 0xf21642a819) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x610a212422843084)) (.fork (leaf 0x10e18d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846f8dd)) (.fork (leaf 0x10c16f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1bc33863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c22844e891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1ec3985b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdfdb824c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae35469893)) (.fork (leaf 0xc217c2b81f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x15a29416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd259d338)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x103145) (leaf 0xb2d5e2ba)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x20220438841) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12a824)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3746684d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x16626c49883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61dc39853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xcad8e240)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da394668c5)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021f43d86d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1288a0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea35469895)) (.fork (leaf 0x1021842e821) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762744d81b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd9dac248)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbbd702de)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023f4768bd)) (.fork (leaf 0x19623445883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22cc240449d91fa23dc513449787420e8c138449584be221c240c8b704ed11fe18a827088fb15ec051821c88f71b2c35844798e4e2a9c3904477822e046413a447588b2156a230c57d0a9d11764ad893c88b7153c22cc39d073609c222bc22714c6088a12fca191106097c443439187260e4413842f990b20be220ec46708ea106e42c88ee88330da41b7827487cf3a3c74f42bf857e33ba1f1c2bf19d90f7615f8cea87b30afc67443c1857e339a151c2a318110efe1518c06877b0a8c60243b58546300a1d8c2a318010a9e1538bfa875f0a9c5fc43ad854e2fda1d5c2a717e90ea61538bf285630ac45ee43a785622f6a1d2c2b117b10dde1588bd686e70ac45ea435780162f32195c2c116f90ca61608b7a864f0b045bc432585822dda184c18b16b50ae615c8b4a860f0ae45a442bb85762cf2161c2bb16750aa659682c305522c7a182c2c316350c0e50786be85b7283416d430191d62b2c47742ff93ce20044a542fd942a02a4235810885f721c417cc91311d10bc63938a9d0e490b861cc827085bb13f417a835a859b1fb44ad8816859709ec32888670c890b260868a14858f340417b8d02857f338c0008ce4805b2854084802d021d016619e805906890ade1c1840105c60fe215acb5316aa024632c809114310ac65e8827d17a50a9e5f786d117e10a965ef8a5f17c10a8e5fe828117fd0a8633f8a16831f2efc5de8a5b172d002e0058bad1775002e163818f05822dfc1598b71057e2d8415c8b51054a0a8c15382b1056a0a840058e9d1d362b82005c00b15dd0a861508afc856b0ad458342b185622c52153c2a716490a8e1518b34854b0adc5a1418f85820acc0c582b905762e4c5ca8b8117062df45b68b6f16c62d745a58b3d05920aa41528b1d163e2c64586818f16150b265968b2702022852163c2c10566062c5d38ba9172e0b145c78b7d16de2d6c5a98a4516a90b165cb8b8114a62e0a161c2c3161209e458542c3854a2c32160cb7304fe2dd2159c18b057e2d7a0c5c2c105860acc15482a5165e2cc45948b1d163e2c64586818b16150b0e15d8b3e85830ae45a642bf857e0aec15b8b40857f0ae45a742bb966e000c59c42b9968a09ec5a342b785460acc59942a3854e0a8c59142a785620a9c58942b1856a0ac458242b5856a0adc74d8e9915bd0ade0058aec856b0a8457d42b385460aa459042a3854e0a8c58842a785620a9c58142b185620acc74c8e9715b90ace0058aea85630a8457c42a985460a9458742a3854e0a8c58042a7854e0aa474b8e9515b50aa60058ae8854f0a8457b42a585462bfc15282a71d263a4456b42a780162b92152c2a115e50a8e15182a51d2a3a4c56c42a580162b9a151caf505432844578400b941a2b8a004c009152e002a14fc009152a002a14bc0091526002a14ac0091522002a149c0091516002a003c00914ea002a002c005146e001a140c005146a001a13fc0051466001a001c0051462001a000c001145e000a13ec001145a000a13dc0011456000a13cc0011452000a13bca13141e288a13aca11141a2882139ca0f1426287a138ca0d14222872137ca09001509b6503800a84d7281400542699242002a133c91f0015099640a800684c7204c00342619022001a12fc80f000d0976406800684b7202c00342599012001a12bc807000d09563ed800284a71b7c00342518dba001a127c6db000d093636c800684731b4c003421b8d5a000a10cc6ab0005085e3398006842b19c400342118cde001a107c66d000d07e6334800683e7190c00141e18c7a000a0e1c63b000d06fe31c8006835f18dc00341ad8c6a001a0d5c633000d06a63188006834b181c00141978c06000a0cac601000506462ff8002831f17f4001418b8bf6000a0c3c0070bf200120c2c0070bee00120c1c0070bea00120bfc0070be600120bbc0070be200120b8c0070bde00120b7c0030bda00020b6c0030bd600020b5c0030bd200020b4c0030bce00020b3c0030bca00020b2c0030bc600020b1c0090bc2002a0b0c0090bbe002a0afc0090bb2002a0aec0090baa002a0abc5c9001105462e2800882931704004413b8b1a002209cc58b001104de2c48008826b1494004412d8a460022095c4810011049623f8008820f11f400440f588f60022078c479001103b6184800481cf0c1c00240e586060012071c3010009038617f800481bf0bf400240dd85f6001206cc2f900090356164800081a70b1400040d185820002067c2bf0001032e15d8008818f0adc00440bf856a002205ec171000902ee0b78004817305b400240b782d6001205ac169000902ce0b380048163059400240af82c60012056c1390001025e09a8000812b02fc0024093817a001203cc0bb000901de05c800480eb02dc0024073816a0012037c0b3000901b6058800480d702bc0024069815a0012033c0790001019603b800080c701d4000406180e6000202fc06f00090176036800480b701ac002405980d20012029c0670009011e0328004805f0184002402d80be0012015c05d000900a60168000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x286a1e6c3cd14311f5e00087e08fa30a5c4fd45c3800a205a14fc29f0b851e8e3d18a168f3f1e7c50b47cb910a2862167c001059d198e0558a130cc51f064438a188f7f09f409e43cb879628621e7c3cf14310f461e88a1887ab0f5450c44838526120a1e9c3d314311b8614086e08f4f09ec03d46b184f200c2185c005061505ce14081728a530a542944071800601c215ec27d0d61001e00382bc8f4b0a7c500479d937a286a3cdc00914151e664dc8a1a8f2f1e9450b4795937e286a3c9c9bb1435042e0858a148213042450a45518aa2286a3c8c27b0c8917363d08a16874b1e7450b43278012173215dc3a5064e2f1c0c78bc9175a2ec45cd82bb17020a845c14327975a0c9a3c6ccb9051632da2eacda50baa369a3c4ca170f3e2ac43d145e7942e1edc2f3478591fe19f41804783863e0c8c1384781943627a43af86648eff036c06b82708efb1ec432b86908ef72854155804f02111de661e8733187d043e0878a148c1309e440f86270c111dde1ad835f05ce017413a477593261d8e4ba8ac912d91b6e36d8b2a864f0c9c5da46bd8d7a398a3b0c6bd1cc10ad615a8b568d571aac5b3474f83020624170474d807e017c19f474b81520aac10e47478fe2222a3a2ce3d132a38fa39dcd5306e23552354c27b071e1aa2398cc8d0f06323a396cda51172369a238c32908e2042a38fc9030bb623ac413827284ab23ac12a861e8e270cf4071833e8e1f20e419088ea8e1b1d040f582770e13001413a470799920ca466346f79932326c6468c8f190229c463c46f3918e289a376c90111f60c4419e46e3868a28e41a046df861e119c32646dd893a23ba343c8b51162289a253c4a714350d5e282817b09c10ca63e88a168613153c50d42c58d9e1c72160c147050e06ca159c7030e0a09ca158c2790c110a9e37f86f704e50a96433886304e50a8e20183ff1449062e4768acf11d1002e15286dd05460a9c15c8bed05620ca4184800b03160acc1608bcd179e0b141ab8b83177e1a1c5aa435796b62dbc1ab8b81177a2d8c07e8a1486af2df45b58b7b17222e8c5d68bb686130c245c58357031e2e7a194c357031e0ca45d18bb900162f3a36ec6b3182d0a966148c270dba0a9460c46dd85722fa41d783bf074f1acc60a42b9874e1b741938bb905720ca45d246dd97960c9c5d68bb4864f0ae45d08b9f058a0aee1548b8685730aa41848b8c85530c9c36e86df05720aec36d82a88dbf0ad45ac46dd8d562da236dca15164e015c59446d999aa001c66b46d79a1e001468846d59a3a20e468f46d39baa11b46eb46bf9c6613cc71a46bd9cbe159c72e46bb9cfe0a7c740432b9d0e0024744432986122e4419586ab05662db2184c3290d760ad418446bb8d562daa359cc0b142e1c1c60646af811623fc50c46ad8a4209cc41588e88d572d8c0558b648d372ef45df86a10d3609da354c08500f51a9e50c838305aa0f52352c60f0d191a8e13b869f84fe09d234bc2ed063e0b3a344ca1b10ca1902340c86d0c9e191226ac4d504e519fe49f8ac1128119ce4408a188ce307b4512466b8b0219ac337c6070cdb028413a466b82a61872334cda51b4e101c4678a188ccb286c4dc8ad113790b861ca82e08cbf01a403682048cb325bc55989768aab155450d464d883209d4025851e8c8f286c4f389b88c870fc406f83f68acf272c2b38a1a8c83271c4df463f89c6139c512463d944a0a6c11582228c77291c104463982f618de0a281d5037118d61168145041518ce02080fa8c6311dc13a803d01f518be416883304e518b6248848f04e118ae2368364827728643f888fb10ca271c30f4139800a04ec09c830a8c5328644438ac11111189620c833e8c3f220c50c461d845a0892303c21d044602cc302c22f04e9180e34e869f144d18064ae895912ae256c13b86970d32289a2ffce1712be38622fec48107e617ee46585f991a209da2fbc41906c517d646588c711a209dc39d8a268be7081452082088be30bac20883f28bdf15f42ad45ed8d461a9451345eb8c9e1a322f4c0b104e9148643e85208bcf285c37587650f3d179650b867d0f6e1b943e887a08bc7208413945e18b2a254a2edc87b0bb5177e73285831ccd177636582728bb7208447545d98cee21f447545cf89fa173a2ebc7b70f3d175646088bd04ed174e6218c568ba332341198c8e8b9f0bd41b34111822228522e5c88b143117260f0821904e5168e48185a28b8f253456189508b8b1bac2e0c6b50d6116fe72382951c9116f63628276880f36942038da682270aac08945bb822628522d9c3850aa5043650a8a49021916c66bb8d8c8b5b37841498de28b5726644bc459b9cd2166a2d4c4850a9d169654285568b4719f440d88ec8b4314141af45398a7239ca2cdc5391ce116664ac8957144d16564f189db144d163e43d85368b1b1bc44ba458b8aca15522c4c7510d61161e2b285548a8f19f4477453d917e289a29cce6d052e39ba29bc7670eca09ca293c8790a4d14c63b1876104e514b637889748a571ba44bc452790ee09ca292c21704ed148e1328276892b125450c452190f609ca28fc36314f60d7a28ec2970b1d145e2a98a1a8a270c4c186827088ff0c7423f44ef939a26ea26ac6cb0e391326202840104e912ee371847a896b26f450d44ad890a129e2bd854e893f243c48a8a268903) (ReplayFast.packedGroup 6 0x28643f889d70c3d273e27a84e093431edc4d049cb8e9626e44dec6d1129526e62c0815b0e9526ae2be854e85b31fcc16c8a18935323e448285988fd71fac32549a789d6010419e49a58442298411149a384e61bd415849a18dca1ea24cdc713119a06d24caca1b0afa0c224c5c6fd0749262650d857d0b1526164e385670aa925f61d28aad0f4525ce4cf82c492c71844158496185161e8a4a4c22d029e246237ac6f90dea09ca49fc18104e124de30089230c2a1f6a375c465019210ea320c6ef0dd609ca2f8c2210be208b413a40cd8732033432049358df626644b64929845e028411048c98efe23222e0c6eb0b81249e3f387d6924b15f42c187989247256c4ae82769243076448fc03f0aad246e52383d292330894526822691ef15942b3879291e31bc44c1897891bf1fa432548d985aa0b3a46aca190aca02141e6458b8b16286a469c48d091609c2467c1b114ca06ca466c1d503b209d2464c4650875190605380810c81231614381430365230e50d89c70f25064e01b81930d611fee3fd87d6907f20dc47448159202114450c48139b6236cc2038d991af63612408ca1911f6187a407ca170df21a141d2480d9bf238221eccdef1b9a0f62405cda91b750eae1d58d9a901336046cd48079b0236523f0cd591add1f566978d428db334bc6a446d58db21b52386cc93194d1c1e6498cac8de731a463e46d798d2320a359c6b318ad1b0660e8c3486e70dcc61746bf983a30ba35ec3c1102a36aa1e0c3ab1026365a1d5c3ab1022360a1d5c307101e35c2183c2c70e0e356a163c2c70dae3512163c2c7060e0eac1e08cf8858f0b1c69843078d760c1c4068cbe8d771aec4058ca88d771aec4048c948d771aec4038c7e8d771aec3f08c6a8d771acc3798c588d6f158c2af863c8d670ec43598c4487630dcc1d88c3086e70ea41b98c1e8063003c006827900a2144c018466788da24622e2c73903c61c322c4c6f504fa1b2c35b85888b6f09f43b285c48b0b1f54333451b93461b0228cc51b0a3112662c284988a2b16dc28a44b98b6e12e2154c2a9107d0b0e1548bb105861afc5e243a985520ea435d8bb28b7f16fc35e4817902e1af241dc5bf1075230640b883a917f385471248bd9c26389245cce151c4522be7098e22915b37d470248ab9bea380a450cdc507c5227e6d18db6913736846db48999b4636d244bcda11b69222e6bb8d8e9113353c6b248879aa23592442cd511acd220e1de8d3a857f32cc15f4881996a0afa43ccc8b193921de6448c9c90c3322c64f485f98c231d242bcc6318ed002e0058c50908b002c627483f97620ea2154c83f05522e2241fcb8517390cae73b832a877f39d419543af9cee39ea1d3ce751cf50ae615c8c38860b0ae461b400b8572002c61d42bb860a308215cc83f074e0efc1d782bb05722faa41fc305184920f61828c22865739e419545399cd614e235ece5b0d7920ee72c86bc8ec3395c3b0482d9caa1d822dfce310b7d205e71785be8db738b436d46d39c561b6a355ce290d550f8e6e983e287bb37441ee45ad9b9e16b43698dda8b5b16b46f348159b26204e6bf88119ada203e6ab87079a821b5e1638d2c877b33fc1de43b599fa0ed21d6ccfb07591b5667b83aa858f0f0436a86d719ea0b1c68246d78dae344a36ac6d51a410afe66282be86ef330c1bb432599820c9236cccbd060d0f0640683c10db232ec3838cca8db31b6466c480d994a202e648880998f6201e63387e198aa1bce62086b3985a0ec61b98c1a87532f0c16143738d7e1acc1d883a917c62f041b946b38d66303a35fcbaf0d772e145cc42b596320ad21f3cb1705690cae1f3832b0d763a12195c32b1d190f9e1f386bf0d763a0a35fc32b1d1516fe2df8e450d7e38ea2dfc5bf1c9d1b6e36d8e430d7e38e236dc5bf1c991aae3558e410d7e38da355c5bf1c950f8e1f186d31bbd0f8e2d68dea87bb0f743698ddc87bb16b46f443d987b21b4c6ec43d98b5a37921dec3bd07b20b1c68643d98dae346a1dec6d51a510ed61da83bd058e342a1dec6d71a310ed636a8d26875b0eb41da82c71a110ed636b8d16875b1b5469243ab87560eb41638d06875b1b5c68a43ab8daa348a15fc2bf07561c1c66943ab8db233821bbc3e306ee1c1c66843778db2337a192c3dd064a1c1c66743258db23372183c3d9060e1c1c66643078db2336a182c305077a0aec5f383ac860b1acc60942c385860ed41d5837717c90b0e3598c10856b0c9435582b5060e0b0c18286da8343372c6e481a11b9211446e541a1920228620cfc19f034202ec31245f5919e17d222dca1b0af2116a0c6ca1b0afa116a03dc27b014601ea09ec27d031a055409e46699b4a369c33486f28c97000441587fd0fc1191613d864b0c89201613d808100f5143628689748d2f000434b480384f6030c051807a8d0309ec340463b845a051431d86348b8309f42e047ed84f6029c03d464184f601ea30ec6411435180e0a7861c8c03255c4ac86030c010a4e14988c5125117ae33a85ea8013002450547e3895612bc10e439f94360e7c23042cd800a0b3223dc27d08f512ee13e84ba895b12b450d47df8d061d4c16547dd87f6292c1fa47db8d1e2a7c34a4557836a29740db45539436155c5448552821b043408847a18f42285a060c27f01811f662ab8a1a8a9f153c50d45598ab2))) (q (q (ReplayFast.packedGroup 6 0x31e2d38a17018e28644328b0f01be14dc41b8a8c81bf2c4c5878b0b0b4e031c50c886504fa285c29a85490a82152c0a1878511fe23ac477870f03021efc0ca8a170f7e1b4458280df0f6e1e220cac6d10d0209cc0d281950f3e0e943db87b10f7a1eec13780df040613ac2838505012206e439186290e721d0c2fa40df942e2b9c27584190c5625ac06f879f04ea1ef40294b05815611b428384fd129e0bdc45183f095ef1efc57b85f3142a084c08c8b049657012c0864b29938e2a92593c0a914292c9620c834083f328640fc8644962b1ec432b868c96272c3c58585a7018e14d42a485410a96050c50c886511fe0c04477846d11d620e40c087bf0da2285c5928755136a14dc58981a50516052c0ac85cd08322c545904b259432219447f88eb03021efc5928b13051625ac3cf4b139432080c10480b3138e2c4c04887c0964b285c3d88788964713ac5864af595ea285a58ac9af142e1e2c3e48a15009609d406f891b12ae256458a892d0f4a127a590c35f06c6141c58fc2f712952c760258274963723bc180862a96331d544e689c0961f2c2c2d380c7143220d45874aa5927a2a944a14b159432271c4328b14962f1d7c4f489c0962b28645198b1391a2248c588c003082209d2587c86511fe23aa586c041036518961888624961719f450b4141828208b42f9411180960442584c0f514492c1e3ff87d695d70bec48986ad90621ab2063c4eb15d616442ce85350a92031a524c22514920882582c04b08e12c0e02a8a149603050c143820295ff19f448188ea95f7113c4d34af99042249a41fc8e9107e2bea063c18115f2031c0a187be95ef285c3aa87af0f110a8e0f281e90545031e50b80c715ee1ebc57f40c7815a025c10282030166031c14584c905462bfc0f4803f036d2bde50b875515ee1ed43c44aff942e1bc43cf899311e22bf641b8afb906a14da57cc67d142d2bde056809700a606e405884c8851f0a3c1014aef86521f3457746ef942e26dc29086ef0f3d2bbe054821c95d7130c29a85490a822bdc2d38a1715d62bbc3db818115e12bbe50b827d15de27e257bcae909912bd63e6880e95e7279c4e04af18516050c0294aef8ece26dc33e871e95d714d42a4854106222baa576c7af0f6a06d2575c3b307720d1402c80e704ea2ba650b867d15ce1d540a0822d029608243df86fd15b60a2c2e64ae7942e060409f87bf01661e243d887bd04112b96164806b02112b8e4f4879895c330f461f81e303d609d248dc46b01520fc2353c38305aa246c35340b7836602dc0da4adf9036240c47640b9840602e41034add85ae0d1208dc11b023a28920a6c141029a1efa56dc3290f9a08921e5ca1907962a0c1e64ad994320e1456bc5650799108e40a846d084623ca568cdc1115e0f744608ac90a7237fc52c8e0f0b36387c369882c94ab0a0413b4a33943228cc3e549f9942e19f43c448a187ce29523a2c74513f1205e3a288168343068445043d99bda06841ec46ab8e8a1aaa2d6c1a10b5920f61f3883c8dab27fc36a43ad93fe0eb21dac9ff0769220e4ff8882860b0f9c18242bb87ce0aea15cc3e705710b1e1f389ff056a0b1a1e0c2b513fe0f9c1e04307856a0f9c4ff83071add0dce15a83e706e51aee1f382b50d751ace1f382b50d650ec61f382b507610ea61f382b50751063e1f382b5031d217e005885e90af002c42b43ab87ce27fc15a83aa91831d1446045bf8e8a16fa41dc74510751b6e3a286da8da71d1436948ad9bda22b2455cded11550f760d083dc87c706846e383e2959737b46f84ac99bda37ca563c6750cf209ca561c1590f7d2b0613882e105e70bcc1f840538366014c0dc4abd8ba23262559c97b12fe289a558ca7509062892557c7cb157a1f02435c86b10da09ca51ac8ff14692ab619487cd08ad2aae646824b191d2a7e205841314492a761b7803d06852a5e4c98974858728646be840705852a564918940952717fc70f4a918fde09da546c8ff0cf623aa545c33f14eb0dac1b68a2494e7244c47a4a6b845e08b4326841905d20d923f9c7f30792024430f408f811a023c30f4a6791f623aa531c087045e082a52fc73b1ac1296e29c882d0b36296240cc819103e09ca422c98112ed002e1f38845001628a4615400b860a002a1f3cbdf028e2f8215ac3e700860ad252cce7d0655295615d82b894a713f42704a518ef23062525c6c30e721c92522c9b3129503c607a80f107ed29064f489c085d70bac20087dc8feb1fd43eb425d84ba254251cc051006b00d43584a3794321fcc51ac6570c3d28ce54f85ca921b0bbc167445188a2243450c425d84ba252a518c57b0ab528be395827685873614154cd991b59063e154818f058528b66ae8a2b9a66351a514cc3d03ba30fa511cda5082e369a510c27904e1094e362895104a61c9250fcdfb1c1528763fc827694270e9c1df4a11858a1b3c502491d987a1d0461f45fb98ca31b22c2c5851239083e6d285fb1b4d07e610781f90f81283e2e582150c3d28360978006941702740604a09987a1ce461f4a078d9e264c1628a05835a1c9208ac4770229280e15e8272940336746d8407d80fa1e9a4ffccf105b233ca4fec993058927ee7078e1e93f323043698539105a0e9c2cd83be93eb265c3cd49f198da3202127c93b049e250a306c60d056127962b2855093b3) (ReplayFast.packedGroup 6 0x1bec303860516920ca41108b130122022c3688629143235ec3c687bb0f5a24544be86870e4a1cfc39b84808f1b2aac632885f10f21e3415f8883111216c4511827f1b220fcc17b82f5112e06844c988ab15a236246ba8d611a9634dc1da8377195e32646428c8718f231b43678c5b129e311c48e892296e7197c0a1845896c7285c3e688370df62d625adca1515122cb4299865f14ba01cc5ae8b7116c614fc5aa88eb142e2d6c37d83a487530aec5c18c330d8230ac0c783a917562e5c22c8051006b03140bc80349143306445082bb189631345148c2b18652b462ff8ad08d671eb424f43b187621acc2e98a2918552dc647f838514312dbe2758a750db92db65448b2d060223fc1c28a18967737dc6c38d9f1b62370459d45bb942a043c51e85ba96bb01a4036820696af14fc5ab8b5d14292dae4158831168d2da64c888f096cf36b45b2cacb1b7a16b25b1c8ef00aa11c25b0ca17003e005c2e6879f06522ae404e860696bf1edc59f4b5d942e007c00b8605013a1edc5894b5b906e20d45a34b3b87ba2b246ff8a93159616b459d8dbc96b32d1c1d24b55803e005c5aa4b578de2285a5aac605013a26925a9c12314290fae1f58d9096a301dc04a8206969f09b4558407380e601e41034a998d222a643494a2f8e5e28ba5a6c6f10f6e2d1c3d44ad19b4a39946c883f31b3a0bd46d88e0715a12d2e41c8a7506892d2600f80170c0a02840604b478eba1d6c1394b45803e007400b8605135d2d0e5df8bbd02462852549cdf71bf6384445f88c10a7229642cd882d15261b4a4e9c9d30f492d0650b828b167f173455c879e967b20bc51a4b3b9b5a20241c28d7a95031fa43eb480b9aa62a046aa43d990160f6232fc65f0cfa285a596c86916592cbe0c58b2d870a286232fc5330cbe14fc596807504120a2c50b86fb16252cb6299822f04092c7e41a82b29627285c2e6879f06522ae411145e3904e178a587ca1b0aa22a1c3ec4b058e0625b257bc8ff11e92ba60dd8a3b03712a8650b83a515421e5a553c993054e25b2551c385143221a43c24a7981ce09d2533c20300ea0822522cc81192d28d64798aa311d1282e4e68a34937b28d450c49af88ee282a302c22d0c09265e1c6872b8aca156a361c72b0d861c924bec98d132e1a1a2a9ca1b0af6154a4acc86f10e609ca4abc83510de23aa3f5c31105b91ee649189508f6b0d8453c835e8f57279c30e474d90ca299a373c6e70c1e0ac230cc9030c321a3a38fc8650e1f23fc47546ef828606f2356c6ad11d11b761a08a77067d15260f281e9144912f605287a6893b030c062827084db112c51240098286002210ac7130e9a09d2109c81511dd06566e08e0f07ba031e5648dfe8013285c33e8195165a031c2d3854b0a6a15242a08213136a26dc10a84dd00110856143862a8427285c3c486ef051e0a2c046809114322194315897d0f561ee43e7895712b2166436e849d04d218a20a0c0a91615002650b86e50eaa17cc0a0826d0f7e084c4ab8959001217343e487cf042a1c3c4c387a515ee23f425e421591de1b7410a40098eaa1e2c14787ab0f72023450c870f0dba2674004470f88da2cf2377c7af0f6a18ae0c08b228bb7176c47588270a6d12f650c8a4301f30b5c13a40f781f203dc101426d938e2a9a10ac815143202341e841958286152429a85a7165a152c2a08a17018e09b44db867d136a2ba43f5854b0a8215242d38a17018e14d4596826d136a26bc4db86ef04ea000c491819501220b6410a86550c2628ca0cac19503022b0a0caca170cfa09f437782750006248c0ca8181142e19f413e87670e3e0c4420c87bf0da218ac3688183142e1bbc13a800305b2141c25e894b05ee26f447f888d09021c3c2a349bd943229dc01f86248fd72cbc0c08a170cfa09f43b3871f08320c443df8ac30da2257c2758345068220542a3846d164200ac13a830b06b218aa3dec091040918ae41f8993163e18aa0cac7eb032a14da387c46d07f51bbe16c867d01b20b5c0718a1914661e1447f85470e1e11b431583fb0a0e133427e888f137a1efa309ca7707a109be32a827684db285c33e827d02862cfc136881511fe0f5450c8ae90dde2c12136cb3b02862cfc50b867d03021efc368827d0f621eb43de87bb0f6e08241018091161e056413788710a42184c300826d148a2852309c6930c2613ac0d94b0f83021efc13e880f0a4227044f38b0e8ddf1edc58986ef138129165998a44967f285c33e81810f7e26b44e289c9167e271c50c8a170cfa20541ea8ae9160a1edc3c44b3f91d62cec3d687bd041209bc4b583a4967b127c1fb426f942e151c1378599121e2c3a59dca170cfa1e2259cc6850d0609ca408c08d01222042527c109149e042a596ca170cfa2cb259bc75f13d727ac4e04b358a0e13f44f3895296670bdc3ee4b2d818e14d42a485410a9606040a18b2c9663193c3f48272965b285c3df8b2d13ce2c4c3d887bd161e0822597c3010f0a20541ea4b2d8f7e1b440ac899312a12c4e4da8788961f084c585c3f714f20fd2582c18109d60b5c13a8af10f112bae0dc80530bd12b9e1738274948728641ea8a43079d05063aa8140954f2864227808d07a12a3650b86410bad29ae02a85a0929b11b45358a148beb0bdc17a81a592a62a9c4a6419582ca2bac41888e908da285406fc0a907ed)) (q (ReplayFast.packedGroup 6 0xd9449185f4859b285c29b86f509d63074002863b184600fc188836f0dba256c1668611104e17d43fb8c209847181413a808b0415308633d82b1142a015c054846b07f20d8c1b784c8983f256c5524c1d828e1172526c3f9149a0fea131c6050415096612c826303490f5e264838507ad306e5c08ae116860ec2132cc650ba231b4522425b84b609940d24c1788d601546094c018cfa30023ebc27312b21f5a60ac57d0e95304e282831106b530163028226970730145c0cb8117060a825eacc6f19022f52608c25704c20692607ccab1aba0c945154c0d9596352a339ca191212195c3394823904620a41394c0b80a618122c5c57d070a159428b8a8f0b15302605383f0980f1d443a98272848710641218a74959f28643398acf0f9530165d6818e9807286447d85ca98031edc2e64b31943228cc598862897ff1c0c15e4ac5929e2b144a84bfd828e24ea5fdc6930d222a64021828b03652a4621e8a9094ab10444658a5497f300ec01781b092c719ec4b14bf785ea160448d4bf5942e1ec43c44bf3942e1d543c44bf18152282a5f7c325192e32aa541c03f036a016c017810a87070e0c1384a0b87e22a0c1f949ff926a285a0a6c0b7029a00e413846bd807e0a8c2ab45ad8d9e25521f3ca0b14310ad656485ad07ce27fc15a86bd1b7d0c9656483248dab2b2436a437795920dda440cac911010afe56482be858f2b24163430795920c1a5f6c9e9170d2fae50c827509920b5c1e94a5594aa09d25f4c38317cf0b8c1674be5889e28625f1c99112ed2f8605880af03712f7e06d804f0d6115862b0829e87130e244348a1893d721c44f5406580ca019c1f8406f87f601bc1f84bdd9a9a297a5edc38107120c02277ca1b10ca13ba5ecca1b10e21e62402c39d014a2012398c72d1b2117ee64c86f70e6217ea5ebc815088e113c475886514311cd636287350e492f562e88c969427158c14f48bf9592381c36b8c9719560c946998d471aba35cc6c28d991b5a2d945bd8e0f117e1bcc38686d50faa1f8440383d91bfa382c71086d30b7e14e4509859b0ec21aac2ff8e1a97a7271c57947278e4e1c9402b850706b52f4640a88fb134d09be1378a18979f021c07d4b4589fa12ca24ac53715e509be13784948dfb285c3af86fc952b021c5a248b3943222cc54a4a1d8f72248c3628a1d12a52f363688a48979708c41158a24979302742dd4bc78b921a3251ec6d104411d66116815314910d861b28a3d06c11d5e3ab875904e52f16285805506b52f0e22a826c97831b3415e474d904a1d325ddc993097e25d217cc82f05f12ee650d8b7d0f312ede48c822d0cdd2ed6054846507e12ece4e88a1a85271a641494ac999720a2c65b42b995920ae45378c3285730ae46254a6f987a30fc5378c2a976335ac6b4838910d228625d7c67912c52eae2b389c707a12ea617383fb01ce0d8a5d3c5670a5e1e72244c48915852e9650b8ba38df62a825d0c08d050e080a5cfc02f005606ea5cec50709fa254237eca170f9a1bf41d242e585ca0b3a306c8270c192e6e4128b99932626044bc4abf831228e24a0c93d157e25025cac05508ce0d6a0edc1db03ae28925c9c53713812d76327879096a309d4302808b00e701cc5a88b5d018100b650a846500592e466238779171f30643608c47189228a461586be971b286448087c08e1f0a943874b8b870a2cb43878a188fcb1f9415287d6939f13944e74b89828a078c0dc48bb96ca36b46d7872d1b22201a29ec8bb0a79015e02b8a14970f1b3c4c9894a970b010c1584b7f811a080a5bec38910ca286254ac7ef14652a462228a248d73271c4918a9516521ae45484a8b9c361b6a4e8c86513a129c66468247191d291e50c83d3148e0f52298c835106e14c2295c983132614aa4e8c9c7151521e64e887d090c321e44308c8d191e32145388c78969723ec43288f484231a3c108868c9577004400a82e105da118c1f84a8b94361e4c55d8794929b18fc54548ad904a2d2a455c913129906860d088ac87c70f8c45643ad87c622aa192c32507590c161828c4a95930ae462648ad959222b25bdcac91c010ef62d68da91b7d0ed61da89ff077a34f25bcc3b51a712b2e1da8d368b5b16b456543dd9b860f72590c51f1641216e009885a96ef05a40b28837154d26be00f89ae96eb11ac50a4aa3872e2a8a51cc0c5147126ae3aa89ab143526ee50d89c71375064e18e8192890f0c7c2434035809e00d2557caaf1431237e43188de85b70b6416d46c1907a1b025b9c38307f9043e50a809d021d2dc641b883504e52db64f3879496b704b45124b578eaa1e4a5a4ca1b0c5a1542568c9c7143526863e6875f1341121e243890c955737041ee48a189e20a7a42dc8d312191e3612e82768e7f216c3ff8a808e6f29d41a242ff93220bfa32fc60b056114fe233843a883723fc20d4533834222aa291c05108b10ea632f814715122cb429f853316ae29740398b5d16a22dc44758b5b16e60ea40c4827f003e005c41a84c312d625a44b38b630c0e00e43028b49065206d4110809101161b443148a190e3a1c9433f81ad0e72148a1d4cb5b15122d0c5ab8c190cbe050c5b68b2d16e223ac41c83a918ca314c4508c5d18e223bc2368d3f1bee14cc52e8b5116ba01cc00f80171ad636e42a58e530a7e389c41288351a561cec50b8ca116c6) (ReplayFast.packedGroup 6 0x30ec4c988f108c60d5c37d8501139e10ec222843d17962854054891b02822924321822316260d2c368832905360a2c1a08725153e2e2401f827498c7315c3b3876516e100b60168c618c86181a62fc39709a2132c26784d30a02273c21284630afa17bc21d843d142a02a435b4a2d9a7e34ac39d8a2c98bb23fc3464c5794360e5c62b47fb8c5e1fea330c66116b90cde19b855698af132c267854f0afa286a3dfc3730f7d315624086550c5130a631382b08ff71fa43fd49d98db6296a411c65713b11096212882318522df41cb88c29853208c1cb8a1a97a714cc4574a579796082a411ca171046271c21282a1097e134c52c86fb0f12177c3db8a1514ae2e9419487cd01522a0c5e9857d0b061e725e9c6430c0d2e66511827516b736942088da69623260440e897894b321745e948238996133c4ca47bf8ba629441d8474190b230a2107cda51b4e288c588820e827f052c09f4425884a285a32fc7ef1285109650a80db14ae1bec62b87670ebe1d543b282a1097e134432f842500b2208c61d465f942a295c0648c5709fa0a8426584bf09a2134c32f86970efe050c3df86d10296219405486fb138e264c34c8bb50282190c17b834b129e1d043b3876516e11d065cc897906820d14496803f087e1d045194a1d987209be459826e80b32df41a2805906960da43028a590a8a14ec24b8a490286052c1048a1d0831296630e858313ce292405482e116260fcc0a1814b0516106403b820a943b0a2c5b04741882e09d234cc5830afa187232fc75509a212fc26584d3099e1bec3b387651326279c5b88b9912f21cfc29b865f143a1d0432a828b05060a243d08c5516b61f243e78699052e2aca3a0cc3913ce21744e38a1d090209fc32a8741068a296431d84188cbf188432f4741887e2e3239cc7390e8209da244c1430911308e14587b71845091e6468247191d316e311865f8566197c13946c79246254c2e387f70d8e09da62cc1430f7d1a4e1cb8308838709fc20c41bf83861a4c0d481bf0e41315e26784cb18ad070e0d581c30e41279650d838d13c9315e50d839713291b0e52586c3037131563ed8043185f092c617869098a710641a5806e96b7273c2808b8116b517762ee8272937b1fa44de46b180721ac41a7834098a3189c5c24c1b88b21a5a077c0ef134d2ec6416859a96b72a441a24107867a0d040838b5a9703140453a45df85161e7a032c2cf00ca09c228dcbb118a6177c28d42cd8bbe2ec462982cc9677314c60d48bf8bbe2ec445f43b198a62e041d84ac98bbe2cea15acbb118a62e0415a4a938bbe2a4a3a2c5df0e891f865d887e091172ec444545b1976216c21e0cbb118a62e0456483c0860f2e045d88c53060d0dce5c083728d772e0462986ba831f2e040c745d398a6174a42fcc5310bd002e629800b18c231da1d5cbb118a62e0456483aa8a73177c29c459b8bbe166a627cbb11ae531366298c5c9897314c62d4c45976235d2621c6d10e49310653a8369017e077c3374c3b9326260437d897892131bec4c0881d0b55186e159897888a3186c22883448c37242430d868c93b324244ec4c29905e30a22eec6cd1295141e2ee8ac488a311442834c398d8a2574562473795221cda61bc8ff0cfa23aa61ac2710efe00e40184c31813a042a617c451067930b601c80db00612f7e01c8bde985323fc33e8a72984f19f43d44c25888e269a163cc5317622e0416387e115360c1a52dc5df1076296a611c14515d202ee05d82089177177c6fb88091b662aac06388bb152530860a3893c983b132450c4b0d89e6260c5864c11938e023450c4c0f943621944614b87905e23b25abc70706492b3e368871c957b286c4e48b5694fb29f419d4a79930225ba076c0ed017a09d202ec09300ba29e2234c469064d04fe09f87be8bef25b441785f69537202c69f485798a6317442b424b8d222a6c34a42478496091c13a49f78af227dc5c34a599432216447f87c0905731e46428abc8feb00fc19f4303942e0c0c50a476b8252042a3b4c0570c4e1ed228dc9671c4e0b36632885f0ba221dc15f8883111216c444b883d057231746388c85193232bc1bb8acb1a9635846ba8d891b3a36c455583e3115e230429c8a590b3620b43698e1f1c1e2dec5b289831b5a2e3c6cc8c5b1b0a09946078d7284b700fc1b786dc83e700fc312418784b630440f98a1b059a061c0f0858b159d09760638e0e843720ac4188272830f061c10d899304b9061e1668c1103e6286c12d851b132609743678c1103e6061a28dc58b159d1176021833c86072bbc2e64187830e117460f81470ede0c0c3b4851b0ed50b3612d8c111326097410d8c1d14322b3c0f082cd12da1bfc15382a50fe930760f98a1b12b6069417b87f90afa0e1448d8a148eeb1bec3ba494392b6250a49fc189127d07ce0f9825b1822256c0d282f70ff228cc3ca857d070a246c50a46098e1a1b520f9c1f30eaa285a283c0430d1909661888a75144a13d41b241f383e621ec283825887b3201c1ec4507954e0b364c98b710436097212ccc1110e2219450c887b16fa07cc12c825b030a00140bf82cd05160a0c1448a170ebe14dc37a87650d0a17341948a1501520c44235850706221a1437a84eb007e0dbc02586dd0c22209c30489a30e2e2c82283c6050c0e089c2bf85730da229d412e899f0a0e)))) (q (q (ReplayFast.packedGroup 6 0x195c504891d0c52097c2fc466d87f60fdc173866c942732ac192430b84ea106418549fb803a00845388ae1192e174c6378c8080ff01fc3d347ed814e1fb4321807f04e91e3e17683f08347068c0a28c5306811a0601f836f068110d66ce889f102614cc55588af018e383c70f86d314b50a660998298863713cc4ba429994362ddc50b8c37106a14dc4dd41339326285c09988250df625b2099ca17026610c4215843505321d142be834b176a2852167c82f13fd04ce0998a170533286c4c986fb16ee25b441a8537137504ce4c98133104a21120ccc2ed059d026e54f809b07f104de2b7813707f504ce187831b147e143c27d8a170cfa06641cb846311fe264c0998a17053219f441a8b628533285c4c986fb12d904ce2be8a1309e613c451d897712ea20bc41b8835163e2ea434089fb0506193c0eb82990456252433789a5000e04cc05586910f1e2d72509c57d072e118c4908a128d0315f44fa82310a6e269405586809427284c1558a14942731840548a1493f70c3c5488a75068527d62b7855f0aa91cde187873693c301bc20c49df8512284a34fc42d06790c6e50b867d03320e5c23189930df625b418d8825106a2d8c2be897509e62854054891b0c860bdc1a58341007e181c302832914922c4c368828b0e4a1c744a78be1035a1a7c491478d93be28523a2c34514760d0a35dc97f156616644f08950892715bc03742538d761b520ccc1991429066e129878c83330734380899312ea13cc50b896d104a20d441b831b072e118c0cc88350cfa2d8a0ccc57d0152190c5da8abb06960d0401f80390c0a181c5248329015a2a840cc85370336124c4ca4499915e031c4fd87448927126424949ef93de27d2520c92d0b95277e0548c60939f02a45e5829b043d064e3f889c7141d013e02780c50325251e60d8270806f00dc01848f38152293a456c32907491f86489882f11e50a36146845514251836310860c8f37279c58c47078abe1f62130c7d50fc1095e1308257129d1b0e223833c8ccf0a1c50d8b0d138e1e5454087e9128e3082331ca4f142903ae412897881d303ac074833c8cc31f3c3cd4585929219ba298c09d04e913465b8871e8817027c090840b018111ee1cb84470dd511d62b88a7488c3289c1cfc7c9184d098e1cb8460849b285c0fccc0717e9070e3ae8660831b277c51341258f9a1ea2033ca170de21e7a032c397171501665b888a316b9008e02c8067138e008c032867d142d008e011867d142d0196432871f0a622902011ca1700ce016438f89c709a6133c26584d111fe21941808501139e20d441b88ef172614dc24a89e30b06070c01181250319008e02c806710ca1c7c41b88350a6e230c26984cf0996134425f88ff0602271c24a896b0bbe2e4c2c189e30a02273c477846d024a2dc413e847b028e1ad40d980530046116434b806504e20b9c03182628387016403388650e3e20dc41a85371186134c26784cb09a212fc4e3849512d6177c5c985830a02273c3a686b10f3e1edc0e1805900ce1c7c41b88350a6e134c43284cf09a223fc18089c71726160c26589e3092a14044e7812511dd070e5b8827d08f6116423a81470d2e158c2af805315d209c462080a7068a03c435b8a14831b16245b841259186271c0b58681015628540c68385166207e413481250cc506362f7814111ee1adc2068b30824b1614333406780ce21a426584cf132903be0e18b2080cf0494033805911fe132c25f84d109a6133c4c98a170cfa30dc4b58967106e209441a8357168e1ac42ef87cd14222c3c2b3865f01dd049626584cf073e016403384cf1436285c33e88ff099612fc26884d3186e23bc41b882508da273c28086b1142a15f4587858b031a02a42b385630abe09f435b8b3102c6103444a88ad07e604941ac810c80cf019c43484cb099e2652033c067142d041e13b8923049a19fa033c0670542016461b883516c503be26784cb161e159c50d84bf09a6264c2c5818d04fa050c5b886c303f209da033c4cb099e019c434899480cf285c26584cf00ce159c58740679326016450d8a1509a2132c25f84cf06ae1bec15088ff11de019c2ef846d186e20940778835106e259c2698501139e197c054857d161e162c2b1855f0d6e058c62b88ad020e03d40928023031a09f40a18c5904e62cc436881f90bd622543db83f303720d6439c84710e49019e02c8a170f0a34fc26984cf0996134425f8a530bfe381c1ab8c2b0a02273c50a8c790542286c02c88ff1b7237dc61b8837104a20d44778d2b01de301c39d8b9718ca2e0c2e8885f107a21dc15c8c33189a2e446388c4b105609944408cb111060ddc4448acb1a963584622888b175a02a42be8b0f132a162c2b385630abe1adc033839b1af6058c6c488ad020e03d409280231b4a2ef413888990f7e09f429986f3166222bc44a8d910e0d315e02181068f7f30ac3df47078ba21cec6958d3f1ca61c1c1928a2d189e362c6ce8db11556031c7078e1f14b61b6c70d8e0b1bf62d946d68d991b0e1f843ea86d50e1a328261dc6d10439016662b886500b110ee0d7869080b3315c02c8a17138e2c5a02cca170cfa317c02c8c0e884b2f2c524405998ae1d5421284bf09a2134c37d846318c630ec358843b142a109c02c443b89a2315c267842510ca317c26984cb097e18742c189e718c6) (q (ReplayFast.packedGroup 6 0x15e433e8b7503f2055c28c80390682155c1b4866b065202fc55085cd0a6e0a2c0a680a100de0ea41f987d90ac62a7a250c993005216cc50b86fb094225b22fecb471541171641a85c48943122c24684a3094220e437d85790bfa20dc41a86fb0f9a2d1c55045fd925219f45ba830302ae0a2c1388039068202dc20c45c591ce2d8a2dcc2b312e90bce2bc827108b20bca2d9c4f3142e264c37d89748b5f20bc4ff4595988e312a074c0e906791466469820d06a90a9e15389748a2b13cc4ba4511972e30642e983b114121a6a249c36915b90d56289813686a3157c2ad43499796081a12bc39d172108360a18ac283af15942d941cb8b8a30fa0abc39d1811053609b801100720534592413788b2216c13841339aba313a079c2ab05f900a60148a170266264c50d80f30e0225b441a88370a6e303a079ca1b13761d9c3b28b7112ee25b433382b281d30d2419d409b8cb61912014c029142e24d44178028806b0de45e540298052285c4c988250df625b2014c993026e1c0404d81370e0200d40998041142e0a1c4c9896d12ea13cc1468341069a00a428781cb14ca05d40bc81b108b205140d184190ade090c5068a74805301042798341069a0a1c074804109e60d041a6834f06960a1c014815700521c040ce80f282af06c40a284190afa02842ca810c81d30d5402084f306820d341b4834b067a113c40a828d0d021c041438993033a15f430280e9050e1f343678a0714961c940f1841904fe021c0508277041a17f412b81d681d30d440ab80f3188203a42af820c86ab06c40a184590afa068a0ebc5670b9503ce02084f306820da43408287106a20dc0eb8605067a0d341a7828d06aa2a1c079855f1882055c1a8435589e60d041a5857d123628521a8cbb7016219ba079c20d01e604320ebc7cd168e2a8209bc133142e264c37d809b0df60104143899312ea13cc05b834108320d2c09b8a39142904de462834d08b215f4037409b907225b201ac1330082264c0a880350e0225b44ba883909e61b0c19e834108aa04b42d785b90a320734288403582a204cc0208a17050e264c28a84fb006a1ac441c835106920d544bb84f30c6e23142ab89210676116428981d708aa112c512809b092604dc207830a8d6304cc0a88a170a2a00d435884f3142e264c37d89748d6301044628557067a0d0422c845508960d2c1b4834d0927233424981da806b0c4c0998a170a2a00d450a45b586261ac228ac1510082264c37d8a9712da13cc41c85570d860cf409a84550a2214542da85ae84db29d41364be18aca35ea5eac46d069a23bc40a874497a719dc387426d84da1d125d4c44b0e892e8e6d28da7173210542068548972302941f84b8b82aa1d2a567c75f154129c60fb855494b7157c20a86290122195c102c20514ba081a52ac5d318dd293e4d286430c0928ee2e986f28ec30e04336c4c90cd9197e6d28da7144622fa083c65f020d1aae35587610b3527ee5598974917f234452a478d8caa234431444d5854e1352334cacf044116fe6a38d99059b35746278d84833728440cd42999246253a099c133142e1e1461b883911fe19f4477846d059a28fc412851b053215f44c985bf0cd21c040e581c912ea2edc27986808cd304cc50b8785186e0a6416688ff0cfa23bc2df883908da28fc28d850f09f619a239cc0390aad19a62be8a150cd2053c60a4669942a0aac054866f0446042c2fcc921045608c409384f1144916fe41a867d16c516561b1805d07e5146e173836906c510d661e8c3f15c209fc39c42cd93260b344128844859b04cc14c8a170f0a30dc41c89930df625d427986810e7620d469f88ff0cfa23bc5bb8d2b1b72306415d82b910ae31345c18b8f189631cc4308e071b22389c2ff897f12f60b3441a867d16c50b3663c882b0afa220444188890b2a0e146bd85b1194207e4657826506ee32ac56583251a9628b46b08c4f188a362c6ce889f10262aac1f182cd19421bec6c8828b0bbe173429b87c90f9e394c334851a859b0b340a281431bee116421a80391ca60d0429b8ba506d229c2166c3851af615f463c86fb0cfa23fc6c882cd1b4a369c5118b5b17320f6c4688a550c6a181c0488a5a859b2e5c5c18b8f1896319463685d10bfe306461586bf1c0e389c1668e530a9614ec45f8209175a174c1d886051412293a2cac73b1a7e34ac60c82bb0572215c6268b83171e312c63988611056220444188890afa17fc23686fb0cfa30ac35f88ff1c0e3644713878d0b2a05146fb8b990cda13246bd85f90b6232c444b83770a662b2c4578d4b1ac231142df8ca08b2b1cec69f8d2b18320aec15c8857189a2e0c5c78c4b18e6218441588811106222463c897b12fe17fc33e8c2b0d7e23fc7038e27194232bc1bb8acb1a963584622888b147608b44fd8cab064a28b462781f90c6a18ec10480910ace18a46fb8269086a394c29b87890b2a2e4a51dc57d11fe37dc51d4b19942e2a463e68ba294e30ca43374a5b865206fa527c0050d351e3614585cd06521e322cac7ad0b2917e663c826513ae17e251dcb751b222e64336889717a616fa21acd911b1610d22dfcb991b2213246bd8d891b3a36c455580c71c1e387c36985bf14b614e472983af138e0cac2fc859b19561d8419286ab145a386c6278e0b1b0a37ec6cc8b668bf331e45ea82650ba6) (ReplayFast.packedGroup 6 0x201606188048f7b0b4c5f447a989e62eea2e0c75b0d9a1702076c09501d91cfe49589548e6b2f8445d470d96ca20246d646d58c4e1a763e689fc821304244564665942a046459546618f921cd230ec0a304e117ae2b28ba08b8702044014059942e1dd402c42c9809604a4164433585161e7a02cc059004a286c4f3861c86330c6419a4475810a01ea1e1c0d700ff026403f41799216274a0bac17902ea09c219bc73f05650cd60bc8bde864b022c06041cd8f761eb42cc41af942a2d4c618417f91460c92096c82f12d9016602c804102fe071c0e68a170df6264c2ab84f312e9016650b86fb132625b450b867d00b206bc0964225843a01b411241bf866a0cda096c993004a30e40bf850f038e073450b86fb11b620d441b897511c227fc4bd897f0aae010c0e885c3025a06fa0e8c9ed0cc106be50b86fb004a264c47388db035e2c5421f8043152d01664c98025187205fc27d850f1072073c0e381d1039a285c37d8835106e25d447f867d13fe25ec4bf88ef0d02245402c877d0f62301c30087a90e322b1202cc5570086170c0df83c30e8a0da423a867d106e20d44f98b4700b111d6549860505120a0c23a8224878711341e145c389021a1c3d6869d0d1d0f0e2b283c308922f2c102417f942e00944c986fb02fe286c4f3866515fa25b20bfca170cfa05fc50b86fb13fe01040748447004a240447788eb10720d041b4868112ae264c5b18a150c0a15f40548a3d13bd166e3e687490749141e19483a488a311441a0417f942e19f40bf43ab992e2d5a192c8a712a50c1e24089230caa223201ac0350c090af63028204835f2c543be81af057904b64ff8027061e1a0421f8565152e1d14021812d06d60da45e58a93051629743de868c83f31f2455941bf8c5224ac327850682ff1cec4c980251872166c6958c1905760ae442b8c4d172e2e0c5c78c4b18e6218465082bf1106285c37d8c2b0e5a389c3a08b7712da34fc2e28835111231e441584d503f232bc7298c6504ca0ddc2e88cab15960c946a58a2d1ac2313c6228d8b111622640bf8993142e1bec4b68b7711fe0c3c0128c39087210ac54b874500860d3c2e181bf06520bf20bfc5eb02fe247434d8bad060e361c6cf83ab1b6236b41ee83e3093117ae4c98a170df625b44ba88ff061e009461c85eb1872120447f843f0c5224ac3278ac50d962dc22f5ca970e8a010c2e1c3710902170c13f865504221064314828b0c75170e24089230b8609da2cdcd2b18320aec15c8857189a2e0c5c78c4b18e6218465082bf110630ac35f8a170df600943968e271b7230dc3c28b77106a34fc5d6814d03f21cec0028c79105631941328889195e17443798cab06ee1c341928acb0daa34cc516826117ba313c6c38c451b16367c44588991b622aac1f18e070bfe22bc26a8e53118214e41d7832b0b3620b43698e1f1c1e37dc06344d58a6e29620dfc835037e193c5b884d50d96281215ec9d71439016647f8837106a1bec02c8ac30bd609cc365892f05792b0e48a890f0f761eb42cc4059958a254c36580588d3f26043f8893a886f10dc34f4a97932625b44ff883906792a4e31d856516a129962be85848cef19dc33d827294b7244c59e44999c0e37dc2ff84989497174c36b4a41912a23ba506c419068524ae4958a4093ff13cc5dd49e1906a1cfa4efc8a9114a252a2e1c7f90fde170a154c2a907b9247e5c78c4a91e7357c62748bf8f9a2a8244fc67d186e20dc41a81f88fef1a0c5b841258df60492361c2f513c11ac65df812917791a4e23582568cd7010422a84f101d1199e0b58bd283b30764038465b96ba09ca079c0f3142919164c089748a23144436a463791e628522dcc7df156616e22fec95b0fee254a1a5c34b0e8917c623280de8b6b0aac084423f80720d0211dcc8d191e08fc11d84188b6720bc4b6451996f6383a288ca3b0e1900165cb8c190a22174c0028b3a84c334ac69f873b04c110ee21d868c894315bc28b44459a8e04ca20ac5d1192d103629a820287b726044128976875323ec41288ea844336946d3840d082a28920d1ca1b0af21a4a012c993004a20944224157995e0dda0a4cba3123e2e6209bce1712be3862012c025142e264c09b8a1b106a20dc29b88c2826f1bec4b640bf8e921ec43d14029882e22fa013c593088a277a012c029004a0e5c2bc82f5176a2852012c993005216cc50b86fb12da20bc05f883916ea0ea417a857902ae12843408837106a36e4713867d11fe04dc69f873b1a56328463c8c1905760ae442b85d110ee0afc4418889189a07e46328c71190a326465783771596352c6b08c4511162dd4340850905ea15e401280270a36181433583291542173429b828b1ca6075c6bd8d89029208846278a2d064a32ac1328c4b171e2eb40c7414983ae0d0419e86810612068c1fd81490362296c6204137826e09f40ac8b711252193c1ed83850c5217c40548a1487b72fdc50a42219bee36446ce889f1b0a204c6cc8aab07c6031c54984af16ca08846d683db1b49128641c82f50af2128c1d481571252234c012834108321d6450a43a9906e20d437d814c817f264c01485b3142e1bec4b684a1017d05363e685fc817f20e437d8835106e13e428480bf05ea20dc41a88390df615e43e68b47074a0a8459c8a150b6a09f42358257026d02fe106868105ea))) (q (q (ReplayFast.packedGroup 6 0xc2e1d6830a8933271c58b448d977e17b45de44898302122223ec565070a17ba06fc57d01bd115e2b389c7161d10862be8b8a858b1bd413986270f9a0b1220ac0b704e90fae59c87e9160d0f6e18b8c24877f159c4e38550874f0e9c1df439f942e1d543d889f886fb0aac054846518c10d56402804f0c590c2e1ee8498854f0e142c3426d938e27aa0efc08f14ad072e25584a50a9d03a6187853e80f3063c35f40599a9600de6b088e6800b264c1ed8a17000a01044c98025006e0a9c2238078806f00dc0028447142e010402c80e909e61bec286407981d21bec28a4037942e34ac0028059004a00dc60c82bb0572002c52d8c370cfa28545d68d3f1072063c33585090a1613e439d86c118561afc3938c7310c232844518539105622242bd81df094601e41be826d0616079c2e940798ada1c1a002c00513260e7a002c0051326285c02c86fb0a2a13e42848025054e271c59b857b004e0d5403c84a31492285203cc059004a001450b82a7061e22044e38b370a1213e44c986fb0a2a009c1aa857b142a119c3ac8a490396056403c439f904a21121aac23104561cda03cca1513261bec4b68a7b106e20d429b8ba5065201e4138805115ca17da153c9c7132630dc47f867d106e20d42a38b930a6e245448789dd114e2d7437d82a715661eb41cf4005800a129402c4005800a016401b81a2800b009402c8037000a285c252837c800b009452d873b1a7e34ac60c82bb0572002c5c186c100b2142c61586bf0e4e31cc4308bad000a31bc64386f71106222401b8355142e1294185437d91fe19f44778895186e20dc41c857914b62dd427c8509142a075c18487d907d6159c598827d08b60144451851f06d61ada185c8ff11d6296c39d8d3f1b72394c695872d1c4e0df4632830b06ee2b2c6a58d611116225c65088a3142631e469984a70ba21bcc6a38df70c1204cc2998261120e2b221bec6fb11fe23bc487891511d620dc4ab89930f62195c6038c270af6129c3e487d9150a18a445a88930b710d5633e8a16806f133c01b434f85ce0fca121c58904850d3602580708617319463686d7082907fe14381ff1645090e46f8b388483367c6d8420d8efe1dea0f3cc3d03ce30fa01bc037142e264c41286fb12d9077e524803517522f2a080c1df000d00de50b8037020210e444f4101942e1bec01b8439020100d65e5837d0069072e3bf81591491070e121824114e904064c9805912da20e469580371942306415d82b90016319463888610a72285c15080250e5a389c6dc8785083620dc41a8d3f142a2eb4236850b0e76063c61588890d821afc451872718f220ac132815714262b2c6998bdd1a8e222c099890711320c2c3d4857b0d0206742bd87590832147c08087e2833b007c08ac09d0c0d042638187fb0565032e33e8837106a093201bca17004a1d0401b80cb00b2285c4c986fb12da04541878a8910b613e42bd859302a210ac41b88350e8a0dbc01a819d061e1d141a7867d0df6264c28a8537154203a40848adb02b200e430e8a14833b0544187842b0e8a0dbc2c984f9006a0da41b58a1509f215ec3ac8a490dbe128c04e86b70aa5032e50b8037019504e633a81c2822b0c3c1a684210e89032e4c986fb0b8a25b201bca17113e285c3c28d3f0e7634ac60c82bb0572002c0128bad031e1b0402c850b18561afc3938c7310c230dc41c867d17aa04e44158883111231e437d841b142a20d441b8db90e5a389c13283771596352c6b0888b1942284c6998d470266241c44c830b08ae15ec3ac80370946123423e8a4906aa08bc24d40379a7e1cec6958c1905760ae4005818f0d82142c61586bf0e4e31cc430882b1106222463c826506ee2b2c6a58d611116284c6998d470266241c44c8df70a6615ec3ac85d118ca13e40a881cb006e098430486f30ba6001461e8c3f0cd60a1c0f3819d019500de1068df70a6617442bd8c79031e30642858c2b0d7e072c13086090de6001408a803706a9126e02884190a3d115e37d867d083630dc41a8837138e14dc5c9850d0f1227744bf897b0d650c2e39d8d3f1a5630640c786c10a1630ac35f872704ca32845098d331a8e04cc2e88c650af613e433e872d02a20ca414d8aa10b9a14dc3d687bb0616174c0028c3d187e19ac1368743052e127a185c6f30c1209846c38d9f1b622aac0d084a50397394c6c38ac91b3e1cd428b4139986e19f445140f7839630f2065c04104da157c07b8a67141901e650a84f914f614244c9847d0146242c24d815308ae16ec01f80790196106413a830b0e8a04e4584490b942a09ec23e80a3054e054c22b85bb09e601e4592411588fa028c0a987a90dc60da41a6834f022922061d0890c8cf319e40b28c5a8fcb20840b787e48ccf059433343b591020ed215fc2bf0769220e44088828a730afc44143af8a720eba1d3c539074d222e622888a920f31146c548e7988a3622182c30518990ae615c8c4c86ef32c41bb47279892312a24ac87109290bc61788726829b053450b4633851618ca36ac7050da9166e2cd8a16817f02fc50b47d38fa627ba45dc9f51435075e0eb8a1a8327064c50c458b8b16286a456c91308da2c0c1af48a3906a2d8a42dc01110b522364e88a1a90af00744d746a78d4e2862013c4f1004d00de06280369047208c50c482d904e258a149c9070525) (ReplayFast.packedGroup 6 0x1e120e1c783038502660a7864080fb026403e409f813e02940048270928f27242de485790ae08dc11e8a248b7b21c457940938126286416a80150022004c547894687cf07340d240d1942e19f43c4828b1525024e000854b0a6a150450b85a70b221674432809305b2033c06882d505a2271c1f388ff0c3e283c0488205139a27444da876516722c6c3028993000613f40c385bc93a3285452c891a8b7b16f43dc49cd823a08121f3c09305b20b5443283e6931f0a0c10449878d9612aa049c54b01251a5e143860500e605142f943d785ae0f5a2f3c8650bce286a289c57d1235066628981988127123c34b4077932625d2034c07700d20fda035c09300d60fda309ca190c260f3a4b4ca19012a184c03a45fb98da20ac64385fa92c71b44367821c927b007400b809f09920fda493c65711fe1a4203ac09500ea0f3a45fc6f5117d23f650d88650f2522b63a98790847308e449e45b5942a028c2da435d86ba29fc1b147fd8ffa249a006c00d0722087e04287a6817b02f405a821e913f053c3a5487f94361d7c571486b8eaa0812323ca1b10e2191a3edc38111911f6650d89e717b106f62648a428177051405d81bc8eef23f44e94735802e006400d86de8c7f24fc27584e08c33286c43282de80cf0c44033460f9436271c3c9432f929212e419745e790d2219445345bb84c2201a241ca1508ee09d404c85ba88d31edc39a42db85ee212c1ad41af921e1662033c50500ce286c50a81af11fe19f44328301048a29ac1b48482835f285402a87b71436141423382350f0203cc05482a10bce11a450a8055055602a408580e310d6183c4a487db035e0b6c20c887e88d31a645c587d882731fbc60f412b8a6e1e4a033c0670a0a038c3db81390cfa11a42ce8a1500aa11ac095867d0f6e1bc459f412b8afa0aac0548b551292216c08589a508321ddc115836715460b9c06f8a4f05b604ac023861889730da425c446981c604e433e87b700ce141450a805508d611a433e87b70de22cfa234c57d055602a43018b5508d2269442d810b083208ac3bb836715460b9c63082db008e049c30cc6190c7e0d0224cc86509310fbe2d888968273141444f85a70b3a164447f867d10b2285420e88ef060201544568c13023a0fbc1f689a5113e169c47f867d10b223ac2e0813916e1227e07187b7111a19f41ab848510b223fc44f8a15091e124402a877f01e5227e20d88eb114a22a448a893712d2254a446c98702f121fe173836689c7138c1b686e2851b1644146485b8ae208c411147ab8bc623aa08ec36906de0472359c2af064d19060bd84ef919a074a0e1cabf04e1047608e81c289730b9c1b244b78aee11cc19344a18da22b12241ca1b10ca28544e3888d0f2a160c05482ab0c0e1e14026435594361d54277406785b2019c50d89c7154a21943448793128a1d943b3833396e223c216fca1b0eaa27343c940738c0a01cc13a42db942a06bc35942498f6e2b1c3cf424588da119c2a34235943621743d5413d846a29d208ec249048a09d2033c31100ce0e5c50a867d0f6e141402a846b10b621a43788785186e17343cf804d0652227c53240678622019c2d38591151e167450a8055027a1414235885b0f6e19f408e878510b2218c4338a8d0c8217341948ab9137229944a4858b114e15f4054891b01be0dbc2af89a50216033c115812b00b60b6c5e5863f05be14a425c895f096d0476282805508d6216c2c88a8f0b3a01343da832d06620dac199811d0de217343cf8ab914c9047614e84a11299038e50a805505561dea069c11d0905019e188892f142a258c069850500aa0b6403382ab01c5019e1aa85c10cfa1edc03387b7130605e433e88ff10ce0a945b8860f11e21f6c346898f0c0221fa033cc3716e21d74033487f90fe2a92069ca1501a6124402a850511920cb449787b4926f24dc30089af8caa2a624b1c13d132925564eb8a3680e7021c03945c99276172430f492f905e2da2486c0e50c09242e02b87b4914f15f428b44698aea11a2071c04d0f6a038c532489f8eb61d745b848938f5e301c3cf44e798da2914509435789d60d5a146c4e70519220636087790b2904f6378867d0279216e06c80e306cd1fee50a8117179104f609e87b70bce1e7c3b384d084db1d7c13647e381b2038c1b0477b942a11ac31b432f8cde0136026830786de1ed209ec77b027a19f447f88650f6e0b6406984911652271c4ae8a150fc6119c02a877f060e043430a86a10fb504f616c89c7130624ec0a38a1508ce169c1908505027a05ec27087e30e820cbc53547e3942a01542be80f301521f6655d877e8ef70e5c22383210b4e161c50a461b9302186a39bc7b10e6b19f43cf4377992e0dda383c4f312ed12862af84a08def254c554894e80b32b2c02c46d798a2155a359c12904e919d615985b28ce72b34339466b9ac2222a30ec287164517de47283a48bdf0bdc4a74313862e11ea11fc313047d111669f873b088917b63e686fb0bd916fe03f8270875f34cc2df432b875e0caa2f6c7b1184d164e1cb85928ba7189c5d745b985ee20045da459388ca037a1eecdad07b9161e064853e8ac31bd4306455396f2352a286cdaf07b90a461488560897b124431684590979142e3168946800b008c00244ab8dea280a253ca39094b201413844a395f209ca24dc77f0a7d)) (q (ReplayFast.packedGroup 6 0x10b441c82a1142e32842e286fb0a6e055c1328a151542303c2ef88f70f322b2c50980d701b60ca46be85831a9634cc26d85b114be111413888e702860b0c1008735022a07cc3d480e6858739444dd87d91b22101c6ce8897058514d649182770ff206921dfca190026286c4718837106a230c29b8a168697004c50d88e3106e20d43ab89c90f25004e0098a19087211f20ccc2d50696236208ac7590e6a045436f4013904a004c50b843311b6238c21c842d10720a842e286fb142a1dfc13e8b710c9e11f450b81990ece26520ccc3a50f220ca405583bf0c3e0b643a2836906de181c2928994802710e42198001142e238c41b8013019e265429b8925000220dc26a891b1429004e00a80130331099663c8a171706247c06582648473257411c895087ab0f5450c42c39bee0b0a292c5831381139650b86f1112512ee41b8835097610cc21c8a170de211a429b8994897720d441b84e5142e14dc25d44e589ca285a28ec99312e913963788a1b09ca260c03b44e58922123c3bf8a1489b70bb446c860f143112ee50b86e508d10c2e20c84ba825704ac50d42c39b22204c161830a89770d8c51f8364895720e41ab445185a22f9a206c6cb130e24cc4a843f19c3639444ec424b8ede1db41254173845a07540b94201845e08021f3c043067d039e50c82d715ba039c52343d585aa0f321bfc32106fd0f3e5678a1686ff14145ca429f8b2e0a7a100c08b04010a7627586dc800f0a7408f800686f7173455a83a486eb1ec434786910c2e194c4914339811610141e842e58eaa18d2151c055142909b6041880284bf2854235810a84ab106408e823f81160812101c6b5097504162b385650f39040e00a801108b215f41f840ff88da119447640fd93021962078c7e7160d034606e8adc817701fc00e807281271f8c1b486e280ff181413a85f3015e292203ac99f129501a616882e480c736bc5b2406181522692019c2d7068d00c640a8300801b1d6432640098622285c2d3867d006613ac1cf85350b221674018800d040a0184004871f023a1b8c228864f0f121d945b8400980c214d41cf800d040a00c450b85a70cfa00cc27580930a9616442ce83cd00ea20540048063142e19f443d887d136e0acc3cf406391d6047411f827104f61e243b28b7080c314d41cf800d040a00c426e8a170b4e285401984eb0126152c2a085910b3a0a2c3db8c23081a051c0a18061142e19f4275871f023a20dc4b58835047e14dc13883a5014a09ec54883291876280a030ca190c261af4264400d8062137450b85a70cfa00cc275839f0a9614d42a085910b3a024403f8a1910ca271c38f88ff0f8223bc12f825508da1a0403485a7142e19f403f8a1911fe2194477846d012200c450a803309d6024c2a585410042007c1b480090dc608fc22882710f6e018403180050c8609b4006406980d20a040a28c23016a04742f980bb17f501a613a8069112220dc5c940bb8876149205ac6e308a101fe26e8a15006613ac1cf80930a8216442ce80850116002413880390dba0da401c808b142e19f427580d1006a292403f85570f6e1b940548b1280ff017c2f4403189ba285401984eb073e024c29a85410b22167403f80f11432021453b808b077200241388039067e00c427580390116285c33e875f13421f342ab896101760852018c035149203fc01c8a170cfa1edc3728b13083200c41b68145016a040c07e898f020903fe2ab80b1042901fe1cf85350b22167410280350a6a0e7c1028a170b4e19f450a80930a9615042c8859d00fe00fc01c8339045e08ac11886050012036407282710c261f7403d878311fe1f8c20e84f506ba03fc55841058a3a2ac2068ca170ebe0dbc06840f190ca271c47f87f2806b08b401a407f806613ac36e8a190b4e219416c833f102a271c50b85470f06283c2e58535073e081450a80930a9615042c8859d045e0024054822d045e11b403f800300960d7c1ae84f505ee248c5e58b3501e101fe13a86430fc603644478891132613f41ae894b00a2258c138810500f500d6117803506f60dfc13a400d8146170c006807f0f4e28640488865138e1e0c47f87c10fe6151c340824503e609a4340867d08321fb42288891111e24541f341f38eb203e613a841905d20d8207ac08b12d2081206fc4eb002e00640f9409f902a2864264861307aa1abc07c4033904a285c2d38aff142a169c43888651432152c50b867d120623b423680330802037a019ca170cfa26dc019828b0f1100ce2d388651432240c50b867d11da11b41cf809f152615044328a190a9621c449e8009012602141388279127e21f450b867d136e21ec54685910b3a00cc07a82a301bd03d60dd814703ea12aa04fc5a710ca21c410182d910fa285c33e89b710f6150450c854b120623b4236893d073e14d42c8859d040a103405c8ad9079e051c13a80f50546027c26d84cd0dea262c5778bcb0da2280c30882b106ea1da204fc275142e19f454680930b22167404f84e51795027e2ab802b0066011c04f84710dea0e92255ca17117e2f342554203942a26042a088651432152c438846b127a00244d689b710fa21ec1cf80930a6a285c5fe867d151a080c50b867d10fa21ec15985de840713ac1018085127e09c401c81b293a30a1c5bf49cd82b60aac114464b84e61484325478390ca) (ReplayFast.packedGroup 6 0x1bec59c87e293eb285c3788af68883243c4fa429f8ad60a24220829e95fb0c5c2d384e087cf182c1f34af98922316257bca170cfa2d7a579c2870c692b9633e8b148b4b160c4f385a48e570e1439549a1890a2682571cd3f0e76222256fc01b05ce0ff2179c46b01520b74244805105e52b764178be2833f067c0d8437f94320dfc0024ad9855a0c9a2f9c1450be5256622789588103020431a4ab58232168601d80fa86ff0b6430f4321822e2f3a06ec37f0642119c02a80dd0b41100602084eb088e0c5c3894025880203940128a1887130e244328ab514990c7e176831f06b52b5600d83d68ef330ac3bc8a7a95a717ec0ab4acf8cfa3172566c463065d21d642c887514321594564c555151e145a096c16902ca04b2561c839061e1c7a560c9030bb12afe3ad8bfe9573005c00f8b508977132425d8274956f1aec4bc47bf8f7e1bca55ac401143101b6050806d04452ac640186fb063627bc12d4aa98b06150c2e24aa5862201323ddc7ad0f76289a54bc05706bd178637d899312f1122e2cc85e088b700540088a1b0916116a262c83909e6131432c48d58df62e6a443c7ff0fad0e4e50c839311a9221644288871536352a548c0550a0a0d6a3c7c27108b21e3a081c46b01520bb408146bf97061afa546c2d515f522460138890950b0e5c5da40bf8cfa02fa53fc67d17e90c6e4c986fb063529f642c8af687f7036407283fa94f730cc2ca43f581b20fd253ccb711101098e2d382628dd70c3c3754a77939227aa2a2c5830a8a2ee2522c01f00422912334c9a50cd129b650c88590b95299e48288a694cb26642d94969990a32621fbc8a711de21cc5b840fd904a03f204ac98112d101b6036809507ed1d0e1b1899313dd1cf661e8c3f0e7a1d0c5134a5f9326254252ec62d06ad295e316847c81cf0e040734a5388c612e2522c4630615290e159862e947f0b544d34a3d889e286440a886511dd28e62b38c1107991ad605086b4946f10641b34a2d831623fc41b82a511dd16b64c985ac8def248c37b4a1d932220bc4bb4a13904a2112296c9830a59283e12d866c8b1b260c2c6461b904a186a2c7c567174e163c3ca4a0390ca280a075c98101d528362268bca940723fc47749f591f223ba4f7c839062225b2395c5790e5516a62d48a1a93db2574362894e93d7160c2be879c93b3098c50d4969808213cc4b4476d8eda286a4e9c4f309d625d24dfc63b09d6037c249827482f31eec0bc49ad8de2309a199c993066525a653e89689343286c2bd85a4914315ac4504125968e04924cec50113391f0613985e30f8126762bb8326931f143c193412d856604b24c3c4f3130624821a1c369068525a627980410679256650c808d0aca0f52499c97f0f7624144e287a4923f26344bd897491db20bc49a48d994361d943ec48bf94361d9c32348a791da2b4c475489392b2296a2f4c5e9143522460ed8ae8911f264c61c462f8c5e1dba096c99102591d86231876086170c3c185488d8b062e9a440c6fb0ed7264c4b64049942a01243b543d987b230ba158c83705611ea624287a8903302a450a481384e620642e9480389d60c4412d47f985ee0bd45f645d7942e1bc42eb47f3904a29e20eac4eb03aa155a1a1c2d706851fb643289ba8fcf160456047e581920a8447443fd870a13241fe42fd86520bf23f1c7cd16b10ba600f80210622106417484fd06c116a62bc85a88e471cbc31087228f8b264c4ba43f588020fd230ec17b0c391ea627587a88f83256407847a98622294a175c579070a0baa2f4c9c90bd1140e0ed81b889ef13dc2818a248f4f0374294479b8152301237fc4eb00821c4a2d5c46b05ea2f12276c82f0b550f9e31182b0842710fc109419790e2244c418867b11ea19ec0cb88310dfe1dbc18888151002244c4c8897909da189c1f3476f932225b219cca1907020ce21f3c85505620dc41f3476d93ce10cc55b8798832f21c44898903106223d40cb899116210c9605083248eaf0bd423583fc8e6f1bec03b47078dd201da035ca150afa02a41558643021601ac13a46df8cfa245c56f41a3943612142d381a283a70aac02a81d28d7b0bdc4008a4c87b3010c34a42c7858e0f622a0c2f70a811ad600e801716fa219460e8b0a88bb2e3416c833c881b0c4422e430d82ce1032182c305187a0ae415d8c1914da30fa0ccc30d03311abe0b3898687d721641f5468f8f62308a340c8bf142d09261248a168cf305a433c433986722862271c31109c511a62348a168c2f229c50d46138e6e285a2e9c6f90ba50d5e188835688a713ac383429188a60a42153c2a7143517b63a485ec83a326740e8451589d61452307c85d0f35169650d85a50a9d17a650d879d15aa1e4a1bdc37b142d17164df8a1a84db0e4c136407d818601f216dc46d05b5152e59f8a168a8f1f14446432386462afa2a0c1690fc9136e440891e8977022c309443396da286a216c021003a2b821dfc04111890d2e50c82d70802291a161c9911621099650c8401148e03641fc42018afe15cc0ed40e789922932009c0130402389c216882501be13ac50d8835106e10cc4718839142e171429b8a15181e1e645d280e70b060ca430280a90445080625d8c1905760ae40058b83123e31cc430834b18ca17ec4128d2b110620bc69f873b1112004c50d83bf106a20dc21988e30872))))) (q (q (q (ReplayFast.packedGroup 6 0x323c1198c8c8bd3286c3aa85e88c93197432488ac8eef1ecc4bf8776866f2c7c19b4879809e297227fc48506ad13be27f848509dd1e1e3c38878926b1a0c56944ef82f62bf2112c22509dd241e29088ea8fab1f546c248f384da070a135c755128d026604c8274831b09ac0c648e78266241a017c67d005d1b76150879e893710fc187849a8d23236c34846958aa62d922accd330ab106ae52a8a4a80bf06ac02f417d82fa05ec3b745599596239a10fca3b043d130e236846514691306054857d134906a64c88b04833b01040218ace81b3286c2bc84850ab1017e0d4869480b7036407283f880a7160c301866e808f005c0ce402b807e00aa017c87111e500ae015882f133200bc01589990e0220bc26e896c805f014c26184f312e21bec50b402b942e1304023882f14d2014c380805b00be00bc0158b690dba014c38080170036011c4668999105e016c0f5802f0056285449a86270e420ca4054810a8dbb1b7450c4b6985421c0450a83a5065202a40854935854214dc49a800103021dfc38f46dd933225b448484df0db9130641789990982286c551857d0a9d29a627984eb133225c437d8a16898306ec02984c109e619620ddc70109b225b2023c1bb036229a43808999105e25b2015c02b008e06ec0d88a690e022664417896c808f00bc02d810c805700ac023810c8d4b059c0b486a48533121414c451198f217442884b3b9676285a5b2c73b006d139e2e884e696c717445f749318b8a24c40d24b5f8e5a36446cc4ad7811a2b5a5aec3290f9a088a022ca15018a01125acc46d12262c9c32144299072205421488ea96af264c4f74ab99a662ae256cc05715b10fe61f98a8707f129ce13982b3178108f620c823d14e91aa605286a891e7240c53946d99a6a1b623edc43f0fb50e0e43488650a9d06de1c38382815f02c405781b68adb15b42af88f296870ec451d8b4301ed14c62988c04924305ec275892095fb13ac57e4b538eca1d9c53c47798b2a1de460c4a9b85ea16042358bf0847f08bc11f48239856208a473c03711ce2a6c6a34113942a119c33240a3942a028c02a84770186044a537c8371709087e1d58a2a814f029c1c3821e868329d41a0423d814215cc11e8222849305ac0b6876704911c9e28a86dc8d83286415286288d1b0a2c143868c8b2b1b042ca872714de1afa59fca3b07552cf62c1857b12a52cee33e8bf2966f15c42bb8a74966b18245708a3a9657118c00d82e701cd294e1878a52962b00e42ab88cd0812103c0ed4af594360e1439441dd83ba2bd256cc0550e3911d62f184748d2715e417a86928d4b2b1c3db86a48ebb0a6c11b809d04451ca62bd8b148e1711bc56c454b854a1e120eec7cd16721d745a38b6b0dea189c2a589a30e52010c38584eb03ba155a57cc5a703152b4e489887311d121564cf880110a9001e141800694cb1d7c1d2485f8df60e92252c3230949063e0c785950e4e29bc03c48238f5e30cc3938779183201e2339ca190fe2275c3398822861b217c53242bf8de628e4430882b057d05be0b7830c91cf358c47349079ac6241a445cd63111522165bc888495972de46a64ac99596221255ccacb1a990c161828c70947b0c14639400b860a002a15cc2b918e128e615c8c728de70ae400543b187621bca360cb830d8120f65c1883c831f063c36045bf8efe16fa25dc4bb143121d643a8a1a858b1d743ad82c48fc71f8c50b46af82de1aba1e7c6fb079d0c9e2378326871321c41c44587861e161a4e7c18115f120865b68a1a84c7098c50d47ed803a2ae205fc0bf142d1bae1c086ea8d6b21c435a4163938e28e20b0c4471479057e3f68a1a80c3160c03040cb8196285a0aec16102c6057c0ae89ce8cf3059c33c438f81ae0e3a293c1690a4d207e5648a1a8ba7207c2e940f1904221bc0784a73903629ca189c5a7062529964308a64857f055c15f4a6595a60afa4d6c6fb14c921de63c85d110ed1ebe0c7883c8bdb31e42e8896889b71ebc15d82b9135a1ebc15d82b9001617b46328c7110c2220c2fd84db175a063a4d6cc79166e17444418c99190a31cc26d8bad031d045e08b808901f5129608184a48bdb17b43d782bb0572328c29c8b3509b62eb40c747af98322cac41e82b90016285c071877918e62184441882b0bf631943a48c190f5e1f344d64b3798f2002c2e88876966b002c639886096631d6c3ae8a78965b11dc07d4b2b975a063a592c76509a121165b889788fcf12243f3456f932221121a8c56f06a111d6481867d114d0e3e1c78474879f1f341e742bd81220af24e8c6cb0b6d263e1cd848688e702342b28b00855f0abc239898e8b6b285402a85b48e13274414385a1828a09d423b85a0864f0abc2ba859f064d1ac65a186b10e121a6a375c4430dd52b7e0108ade81e7285402a80f293430b9c3c7c0e507e5011650a827508ee0114086477186461e3a147c14701221dc4147480b94320e041a543db85b21fc41ed452782de149c58341bd94320e140de441585ae13ac20a44459342286a202c445101604ca192c22f080a0c923fec81b10f61ff22dfc2e10b7d2c6e5968b1796fa286a58ac56511e72b2400484850ab51f5609988f315361f52588c08d0171161e22385869613162453c4b0388e61424193495992b228623c7c46b0f1d0f565f283d495ff05b40b2816b142e) (q (ReplayFast.packedGroup 6 0x1aa413847df8fbe285a3d2c90512fe1e923d4c93f0f511b2641a88370f9a19f45a642558d922afa104c11d04aa05141044a5d943223fc42c867d087609ba003c11d06d6001c53a42b18c1618841584677906a28643278677112a106a327c837143223fc5b8864f0d8120364068a18937b28644eb88631379196e563865a94b71bec3e487ad0b9919c661e8c3f03ce19c2230c6fb0f76118252aca1b138627743ca4a51813a08bc525cb5d0cd126364bd898c948b054c5774a3b8782101c1de4a37927e21d24c6c98d108921d61c78c348f97202c25d43cd810a0f3222ec45d0f950e2e16a838a8e9f19f43b38b2489a3285c50d887511861d9c3b283990cfa13421cccbf7073211ac054874e939b11ac02a8311146d20a63f98981104a240c4148703120d05de362899f030605dc4f687b90b0616e202cc0590f3336442038a00896b12d43cc816b0a4125be20383dc90bb26042f04173829e05ca0d7c501035d2076054858113991d1e1558098890f286c4f389c710ba17121c5c38b090d15c650c89c70e8d15be39d8036830f061c25a42a99b22101c15442a1903a15ba079c2a101e515762ae8571103d02fe50b87cd017d20a6382882912dd2436203824082e705140b943cd840a0f4448683cc945b264c61c489d914a22744774929802e007c4948a610b090d1e01c834694530c642df4a21900e1432003c1db000d272e4278a3492e31d94381879e9283160449448c185ea2dd41b244b385ea15e425948b9850629d243ccc65175a21e244dcbc70bad221e1c284ba90f3063c6368c810cba2fba1f6c2f707da272a1c4c2e7071121de28d84ba8fcf0ae42c8474f8e9e30b43f342c98cfa1edc58941b985161edc0dc425f8e7600da093c1271795043e08782c904e904a650a804b0252097a091c38f1441043e50a8123021d21d65be885d17ed210e425884311e90ec66158c190d7e0ec2430c8bf110223645b8483b91462202419cc6514462d6c32e8b34901b315413b43b1947629441d8409b854a026a016c329142a1194054877f0059083e10783bc880b3194500859b1b4a369c5118d9911a203dc6c2851108091f9630085c68fbf1b9457b43b1972e0ec451d47a78d7a01d23c8c5d118f231945cb85110c120ec650483b11686061434d46e993061ba44ba477990e2296a3b7c83d0ef11db60208b6e898b28f441543f19c3e37ec70580c707e10cee262833a8e93286c438876c8e1713fc195467984ba389c33c46af84ba1aba383c9830e0d1b4e71386d28de720bc3b746ed9c3e1b6a169c2d304e91abe6fd8e1f1c162a2c23886ae8227285406481128dd728a453d46dd883e0caa357c41f074d19ee6cc873b059919e62748e1f074e1b4c20f46139bf6184a15ac3c11b5e0ad21decdad0779198e4068e1c8c832dec45c40c7818e22e2309c0c71c2117a66cf8db28b6b367444d459b9b3a36ca2c8c6f310c1163e72888c08a5f394441d44ff9ca22ec2274ce53118111c6729883a883f394c5d8426791d2099c475416f81221e420b5c16b02dd1076443827287d7160c297858e879f19ec537420d8022083219bcad714310cd66008a168597008459542498492285a14fc87110e90a460b586ae8497164414842258c26285a0d7c57f0e1502ae1e78a16811313a414f406b906619e2027c049009e02240358613142a119c02a82ab0cc602ac3ef833716e2264c4b6406b811228640d788250cfa01aa0d7c0891101056e4c986fb12e9042e2d888988113013c04480490b4e17a2044ca15021602240248a1b10ba1d54461410b8626013a044c04f0dd62862027c8d5009d00ce1b48032809f013c044868316110226027806b1432285415580550b1229e43a982cb0156198c2368a2c80d7113c02086fb009217a450a82ab04da01dc2c48b570636260c04a8a7905aa1d4c0ba83350f62266c36e87fa809f01241358a1b011213fc2c8859d142a0154282804f0b121bec50c806b0b360aac2bd815b02f60be4174822481132854024826b143613ac020817b0b6a16742c8804f1432275c03380890e0625ac1f588ff114d0226085828b15da02dc5918589028e01ac044410b809209ac50d8a150b6a16742c8804f1432162403589930b121ddc024878906f61d4c3e487cf0e322dc456281af0315022602488590556015427580410622141417c837b0126233423b809d0ff6042c23887e5083a259c3a486ec80d71fdc1f5404f855601540278041062214142278afb06860a7403582d506da0dac0aa824b0c82076c044841f10ad16d60248a1504d6286c43c826d1432030c13d85b508da16245b883eb03151d2616c893a8aef23fc57242af8b3e15dc15740e181c21e9a2ecc8eb0bb221ec37a400b801621da024c0e30091034e22f80d286eb11bc359429189d20a42125c50502f623cc0aa81d280d709b4227847f147e09c2024c39f143619f43d8897117ea1d24035867d17ea0e7c4b88a1b0e9215f43a887530bc6019440f8567120601241258375128101ae065806500d6012440189271431012650a806b08d60aac054804880d7285402a846b00d504f609e841892e31bec4c980cb12d9251e4f7833e915b11b4231818a80d728542be889f00d51a865df86a11779083650a80a908ca0832309c7510e06184a354c0d70d511ece1738a44880b34d46a384048cbb) (ReplayFast.packedGroup 6 0x7246dc8829116201665558d2b1afa016206ac70700ba285406a8a1b0afa130460a817d01aa286c030838500ba285415589490afa2b7415084f306a505f650b81c91072220206ac0d51b7220f42748c65057217b43f385d118f230642ca89f106ee0ed402e8a151372381c03084070b5e34fc571873b01e605f40f9882903b234ac6be8c0d006e042c0d087d283e705f450a85af107a13a463282b90bda1f9c2e88c79183216544f88377076a2b8c69f80d51b7201744dc8e0700c2328c5f7855303e606843e9417d942a16bc02e857d0982305450b81c91072220206aca1500c2017406a817d04be34aa0bec2690e7620f42748c65057217b43f385d118f230642ca89f106ee0ed4571805d142a34fc0be8465061e01842038d910556303444b83e30f3200dc6be88650d321d2c0e7832e81ab035450d426991da285a0bec26900ba01841c08a151372381c4178add02fa261c10f87d284d3017450a81271372381c3e9425f9326284a10fc57d06f907ce6c884070e76225a0ecca1b0e9e303a0ebc809121a25ba06ac57d0842075c54280d50d51018650c805d03b2286c3448c0f0b062854030874b142e19f43b287671586072446f8a4283b3285402e8c15098215f450c8a1703a2072441c8880839301745aa82ab1292106423580550f6a146c4c984fb0a1e0724337852d0bf20762093c2af004e049a0e8c67d00ba26444178aa30e8216cc50e812d03521c044c3870f0afa0df450a41738b2a1ba460c412780aa0c3c155857d09821ecc4a48acd0cde13ec09381d8821b180c0b9895f1679042623382ab0afa2524494899307da0c2a07bca590ece1d94084862e80bb285c46a8a170df620f42748c65057217b43f385d118f21dbc4f88377076a1cec4c98c2b1a562b2402e80f714361634440815b13de306427986bf04b621844d68837106a364469f8537080e30340af88971afa097c3cc8df7075a285454d8e07096a1f4c2c18aab055236e41668761145610b459f40f789d2285c37d805d0cfa264c4f7831b04b628542be80a908d62b7c5498605051601ea063c91503a101ee2be80a91625017650b8a1900ba286c4e38881106e20d4432812a80c734fc6c88d2b0ba231e45f783af00c501a6500859b1b4a369c5118d9911a203dc10f82cc80bb031c50b867d11021cdc13481f3142e26b450c80c70e6e25fc44086fb132627bc47f891f10b219f44708a89087210bc52d81d10d0e193c314892b04fa1b2c0488ac50af6285403d875901521d5c02e805700a22944469827100d2193202ec10d00ba147a0f9ca17018e220439b867d04d22854274873b0ba220f463282b90bda31e43b789f106ee34ac50b89ad1a7e30343f383b515922864063872d1af61c1c12f8899110220dc41a84d51bee2eb41d883ab14560b3412083ad0522285c4d686fb132627bc2bd8735072e27640e584a9128207ca148ce0711960f7440482610c123282134ca19083623fc42c8993113a19dc44a88a90d961cfa063cd9109d21cec2e8883d18ca0ae42f68c790ede27c41bb8d2b142e26b469f8c0d0fce0ed45648d7b18561c1c60c86bf04be16d450c85ff1bee031c6fb8d9109d21cec2e8883d18ca0ae42f68c790ede27c41bb8d2b142e26b469f8c0d0fce0ed45648d7b18561c1c60c86bf04be16d450c839719422fbc2028a2b075a0b346cc8291142a2fdc5d68e070f22232c1308a20818f36e4134853319422fbc2028a2b15560b340638d9900c50a4650c89c70b7509a639b897f143223fc37d891f110220d441b867d0e9e21944e38b931406276c4f1846104d2193c2e58939052116ee44088e3072e1cdc4bf86fb123e20d441b857d143214dc5c98a15174a276c4f181030b2600b423088c704fa193a031cd9116ce018c41985ba8b5b104430241d986de00fc0ec44e9942e032c440441d93e62ddc5538659083a1ffc49685ac818f031c30984e88cf3381c33c48b5915e2aac45a497d925a06922c7c5331556163a1a9c46b12360d4c50748cb9bee17fc06388b584ba13a62748a731117107c195466b9bee17fc33543f7887e0fda374c9930dd10fde40a83f68fab21ec43e88e3154d0e261c484ba8db31b643ea473194de1cc444547d39bee17fc2c7c25d018e163a2eec84d0c4e1772385c9170fa5163e2c78a730e1519e66fb85ff0cf122c641c830f0e3d13e627c836d06c919ae50f8e1b0cd51b4e45a88b112fa27ea335c8bd0da619aa36ec8e7059a232c48686dc8feb101c53747a593aa1e92355ca170de20cd201ac605006a1fd2335c6ab0cd60caa545c60b18511fbe3f78a1894f7386c36d48cb880e042a33cc8af0cf11e363c68a188fdf1fbc4658a328dbb14cc55586dc914336642f48aab026e1b7612e80c708e229cc36e41dd82ce285c0b481dc8513113414488a08dd720f4375876e8a5f388429746d39c421b4a36dce210db511c670f847094e7387c36948179bfa382a355ce270d5513a671384e88b1f389c2c7466b9c4e205a2dac66b0b69222e44585b48b6316c42da48978cd6225a44cc66b113129be4458898826704cc6c3402d8f9a00b21e6c3cd14310b261648a16821f043c50a445d955e1172534cb4714e528b633e8a1693bb13f451649718df6285a106c971142d003e007820c84a7094c13049c3938627744e04a61892608fc13a46a98632))) (q (q (ReplayFast.packedGroup 6 0x285413c87050c5a2d04052863904ea15f4321409b968e026c07b8703178205245a08147064e232421e8890835301640bd84eb0b521b1c37b858305ee2ccc2aa86b300de095c2b18b150c5905ce50b802309322a8c4ca409b968e026c139406b80b2132c26b8491091e05ec2758499154622ec2d4867d11be23fc0358b4701ee052418c8027064e23243bf862d087a12f413d81db012229a40b9843a82932644417867d11be23fc5c381490cce152c48882b30d9a2ada0bec67d11fe19543528a99042e1b020a4c82f122e062a092c1251546285a092c023029220bc3858971133e1b3c46f80590b52285c33e86d50f9a04944bc897314221eb4428884d10821aec14986f68293126450b411d914630da083c059127e13ac47f86cf08ae264c37d81a9186e1c94508865512ce041a02dc6fb0996242c38e402d88320b6c096402380b215f450a802313722e2c60a86d1142e00b450c858b08fa0e14247805b0b6e0c44282849b0a26017417b86f1049211a410d89b5136e272c4a5405b94320e1402c857d0982285c024822b01520aac42d8929113e24840dc84eb051213242c28a4f089213dc3ee846f03b603845e5402d80b228540118a17005a0c44282806700ba016450b892109d605ec55180a90556216c260857d0aaa293c538856303e211bc22f8502805b19f402c8ac3005a219402c87851546087c4978920805b141402e4023942a016c50a80a90afa01640168311142e05241ce80230c5a014408e81491546285a08ec11d045e08b420c84cb0f69047637282c880b728642be83850282100c1ff80a908d62b7c02c847d091e124424d8513035e0c442c5839f09d628b4144805b045a181408e8bcb141e012c2a484f5120614a43da895f060226cc2fa405b851201642758403035e0c442b280a90afa088c102829b010a0ecc1dc8a75068e295a011c14910d22854016805b00b2285c0d783110b1615f422b8b0f0ac62a8c0be811d0dca1edc33e88ff00b2260c2a386ab0bae264c4788835106e172418187cf05b21b4449b802306c223042f7417d942a00b40548a170dca15f41644149942a00b402d8059142e06bc2358311015215f42a785550a26190c2b182f70292181408e804b02fa000c33e88ff00b2267c0d5832912c604a44d7829883571b9419a417d89961ed20a4c6e501520b2202dc02d142a11ac02c831111fe02a42be8a2d142e06ec3db86e513f20cd41648b610606151c4da87cf045a1b4449b84190bea2e741b2402d985605d43b7882b00b632840ab883d057e06ac703873b00b2162c6bd8c190d7e285c5168c790bfe37dc6c888d51a562eb4564817d18ca21e43c889f10ab21b642d88d990bd20eb4457802d072e2a8c6dc806315561aba016c05b142a06ac70385ff1b2230ac0ba876f105632840ab883d057e016450b88d51a562b242c58d7b18f23064516817d10f215642d88df7175a1afc3c886d91b3217a41d688af132625c40d7846b09d615f42a78555039213642b1814900b21244235857d0152190c08184eb0efe00b461685cd0b7e12f414581fb03fa2bac52441499b722aac12e8471074e107c3768e1b143e2d9c32f8019029105f647f87b10efa1e94065806502f9016e50a810308d628b402c8a17158621944e384eb11fe02a42be897111aa264c02d899312e2040c235857d00b20e5c2c98a8507320bdc4f681c903a211f424887da80b71d3c55085df06522d7411681f300b213ac2be839d0a9a24fc31f8a8300b6008a0f9ca0f03e5016e02d860683e711ac2be851317ee05040e482f713da07463c687ef04ed07260548643000631843028329149219a43688a04837728b402c8a1710ca23fc3c1899f10860e64499882f12e213b447a897b1222245c24587c90f5a1e820dcc05902f613ac4908a19070a15941a583cd119a1ce452b41ab80b20c4427e84ad090a116c1ce863e83532864270838306fd06860658c3682fb264c37d87b10cfa15f41bd8303142a1f3c36885130c0217ba0bac6eb147905ce0a381b8825b09fc37b4059942e016433e883a824f23fc42c88ee821b15941c28876821306ac5b140f7942e1f1c3d687a281ab20ec50b40618b0627a4153405d855611ac2be832e80b3016450b88391101016606a8a1b0afa016450b80d51436285402e84c10392305202cca170cfa035450d80610aca016402e8a150556264441789130de62b74400838503a204b40d48701130e043444983f70f95035602c8a1710c2285406a805d1372016443889e70afa130460a810903921b4441c8a351326277a06ac05910e228543bc8a1701ee017450b8061071e0aac21f8381137202a41a582ff0da208741f086a702ea30144c3815a80b3016450d805d142a15f460a84c101aa018402e8059143628541c28565055625242be8517015226444178add0376261c2648b0a81ab285c0e488391101016627485d1107a319415c85ed18f205cc4f8837701aa018402e85af1a7e1cec0798a17024e0164274806101aa319463c817313e2174441e82b90bda0ddc2d78d3f0e76285c1878ca117de05f450a80a900ba219434c874b039226920bec5531afa00dc3cc82a9059a28ac3ba8d2a80b336e40ec882900b1049e274805d00c203546328c7902e627c42e8883d057217b41bb85af1a7e1cec0798a17142a15f42608c15024e) (ReplayFast.packedGroup 6 0x1ac695855914022aac1f18023085a144436c8d9916ce00e2011c00714360e7c50b899f00ea1e0c50c809b00d62ac402c831109d619f4052802316fa2f6c2e288150ace2982011c0071436285c1cf80750f06286450a8a9b133e02942fe809b00d62ac42648d7d1942174463c8c65183216544f88bef107a0ae42f681571a561564703846b0fce0ed44428d91080e0fbc6dc86bd149a27b417386b1086a2eb401140a5800e286c50b80750f0635f465085d118f20e7c6328c190b2a27c45f7883d057217b40ab809b00d634ac2ac87650ece086c50c8a151536381c23587e7076a22146c8840707de36e440c899f0cfa160c4f189db1362282c180826705ee24145d6873d13da1ac4011409b942e001c50d839f00ea1e0c50c8a15153619f43c4828b0136267c40d86df0b461ff456089111096204c0e686cb129d026e31d8a17000e286c33e8789051611ac50c8819133e2ac404d8545111a0e24492409b88d60164275800714360e7c1a98a0b16fa0b9c47b8b5080eb01640038a1b073e0c4450b8819133e13ac33e8a1500ea01640038a1b142a0e641888a171032267c275867d11fe21940af88df138e210c34c87650ece14dc40989ed04361bd43138c5107ce292c528822d0832189414e842703a217c203aca19087e022416580750eca1d9c10d806b1562181404d863b050601942bf857314ea0a741a2804305b2192c37c8c288137001c50d8a1700d61d9c3b28a190136285c0038a1b0ece1d941c0805909d6160c4d885b906a6174c251409b800e286c02c8399133e17f410d8a19070205dc1658089087e118c18884eb142e19f45588a0f0f9609d42bf85730ace09fc192811f024225342e28277008621ec2908623134501d650c800714360e7c50b867d0f120a2c31d8a17000e286c33e878914320e3c1c080590732118c40c899f09d601d42e984b50b062aec336893f15e221d203aca19087e0e040038a1b08c60164188899f09d6285c5588a0f111a1f2a032cabb1492052c032406b8ece1d943fe881280cb0e3c51b805880472e5c3b789f117de30ac0038d9118320ec430486d91b3217a455583e316ce14641638022801f003c1be8b8b05c1008e40b88bd0a5e008c19540498f323664154804880c3381c01c405d800e0e7c50d405b885a10d43b08583030d01265b380398a3237dc2ff83f0804713fc36d8df70cc5001e02c80070012008c2c58a188047016450b802300ce008c02c800700920c4401c85a7142a16ac60b82f705ce01642758921142e19f436786fb1326047458c894f1682218c5a3895b12ba18e415886a280930164011803902f6237c50b86fb00d500e602c8a170046019c02c80230072008c02c89210afa23fc0038a170cfa169c5518819149e11b45c340398622141402e8a148047016400380090046162c50c402380b2001c01187df142e28542be85e5062211ac0548059099e24bc016c0f70972181a011c007004601642d3803906221b3c50b87cd09d619f426e84cf1326047458c88a30df627f4503872510c62d1c57c88ad1682015c5c4876905ba00b201cca170f0a267c46f8867058a1a02011c0590622008c39d8059000e32843b7883d057e30ac0ba882b02ae2b8c69f80090b1635ec2e88c790bfe37dc60c86bf0b4e36e450b8d9111aa34ac60680370b6214cc01c8c6513e201a40318aab0c261904238832b083e1bb470d8a1f1c0e285434982f2807301640038a170b4e0684434867d0f62016432b819d11fe1df42be84eb0df6137406585cd060628544568329015e144c054812900da2b9a011c059000e15f450b85a7151e1e1455186fb0bce267c40c805909d623fc33e84dd170e2d644288a4b03e207dc6054007804627d402d800714320e142b28a1500b2248450b817b009203d40308c17062211ac02a835705ce04345358491119a07540df833100720e4c285406180b2285402d8023000e286403080650b1501ae4cf86cf00b207740a6406580b2285c3e686cf0cfa13ac4908a19070a15943af80a912c218e404f888709920bac03a82f716660fe42a184ab01fd016e011805b00ca285a02dc023000e286450a8059142e01ac23e848500b501ae02c806108fa162c02c899f090a1b3c4a582f7070a150c48d4007800e285c01180658d9214aa003ca1500d611ac02c83110046285c24c80070aca0e141538289117615d40328a6b009222e4104406580d62854003838500b2008c50b84990aca2c3c06c805b8f9a0164265809b00b5001e0118059142a285c24c867d00d611ac18880a5182e29ac17b82e71146019445d805912421414275897113ee2d042aa83750c72158c0038274814b008c50a806b01de029201fc03f03d6155a077c05909fa264c50b87cd0d9e126433e84eb08d60c444b884cb09a62d0456c8725171203bc2c1830907060e5c1ce839b020d03be3678059062203bc0cd40a5814a016450a8a17004612640358125090a016a092c05909d60c442708189030211644ca40f780960c1a02dc059062211ac25c87cd0d9e19f4275899312e213645a0805b15b21c945c4836f06b609d417b812c814b008c50b87cd013725c4503406b824a016450b892f02f6008c24c8aa3117616a433e882f142a23fc07f899111be05cc247849109ae132c03581a90136008c02c8aa304fe24bc27589210cfa)) (q (ReplayFast.packedGroup 6 0x45c2be8107142a0ca43bd804b0afa02a41888a17091e1244265862d093a024c5778b5d0166120a036ca170f9a285423580a9142e0ca45ae8aef0ef601b40598b1c822f285c42c824311fe0c02086c5a70b0d041e184861709ba07fa02ecd9100b904064808447060103be50b80ef0df6264c065896c81df28541888041053a0db41b5809d15f60f241dd83c7089e285c19187b11676286c136824b169203bc2ce876d0236215c14d82850201027650b809d0df6264c065896c813b0c4450c809d15f6041c50a8a1b0afa0c8c0a0826d076e18b428b4107942e1ec433e8bf281eb285c2c48106813b285450c8311021a2bec16a8041053a285c227826b1436092c06f826d11e624fc07780f50b3a1db414d8285082a18ac04e8237012e02fc11340f585aa286c19180ef04da18b449f836d06d6092c02083110c7e2d242808b81076e0f1407a410d942e1624083410189d6189409e8100820f0ccc0b2816d0d06139207fc051018a0bf207ac857050a1052038c1eb00e103ce0a58a4881df157450d40e1943235f416681d680b700dc02d4083863a113c08b847f010603ec08c81b717d503662be80a90ef6258c56c40d1943e11c453d888a818336e40858241018102be08c80ae818314cc45a40af807a0dbc1a640a58ca2117204fc47f0429026e399872480eb0ba4326406590a225ca02ecd7b0ab228ac6bd867b0b35016e3fa82cd121a163a029c1590965013609880c0809309045af85e880730bbc0e140238f861e92007c9e1000f001c50d8059001e0c4450a8039004611ac3fc8a908047003c02c8a1508d60c4401c8a6b00922a4428284b9009a008c50b8067055616144a4857f07ca09d425d8325023e15ac11e40499b22008c203800f1a7e1cec60c8595107a285401c846b00b20c4454882ed0a0a013425c8ca1057e222451c882b02ae29ac11d8c7900ba31944f88bef0aa6225c02a82ab013201d46dc8049001e34fc41e8c190b2a28e44158a15007211ac02c831115220bb4282804d097232840ab8a6b047631e402e8c6513e22fbc2a98a1700aa0aac04c8075000e286c079873b0d2a239c6be8053145501263cc8aab07c6285c6dc800f142a016418880390b56381c01184070e7634fc0038d9111aa07646958d7d14561a5416680488073001c50d80ab142e001c50d80390dca27441248332807330ac60c86bf001e34fc65081750ede2854011805d18ca17ec0ab8c7913e217445f78553000e285c02c8a9b0e76235469588031456239c3cc809b055200e46c88007001e1cec0118a17142a286c02c8a9b194201746328c2b18321afc46a88030ede31e44f885d117de34fc6958a2b01363664054840716ce0ef46dc843f0596181402d851104c2201c6be88650d32019201cc023001e1cec69f8ca1185605d43b78a1500ba31942fd815718f227c42e88bef0aa6285c46a8d2b1456239c3cc8d91080e0c344448897000e2a6c70383e300710196032876080b70b2c1c08a1b085a016c57084c901162eaa04dca1b059a04cc6be8261138e076428882cb00b5014e47f886502be176c6954023800e286450b87811432008c50a82ab00a501d605482ab180a0554514406b8eba29d2011ca19000e2ecc50c80071436219447f89c7142a02a450b867d11fa17143b2858313c6008c09c87b70dca151c0be8a2f126e0b241818b2904661b443f4812b13261c8c35c82770e221b82011cd91001e34fc39d8b970ede20f465082bf111235ec61581751056055c0038a1b073e174463c8c6513e22fbc34a85b11bee286460c86bf080a0eb44e38865142e17144ed89e311fa1d9c3b28a1500b2235426886fb126634ac703898d175a28ac246879100460b3401c8d9900d500b6054846b0059014e02c800f0a0a0c4402680070d122dd425c805280d730ac69f8d2b04c20ad4403842d1412083a011cd3f1a5628ac1668d9907ba14345118b5b100e2b84129400f942e001c50d800f10fe21f443d875f0d01003e50b892f142e001c50d809f0ece1d9410d8023142a0aac4a48075137202a41cf800f1432016449084eb0cfa01ac04d8b7d070e2f6c35684c304ce241440a8917014a160c1f285c50ace08fc13a82d707960244057805902f607d40f78ae9038e2732057c2270da205543f285c708fe07341ec40a581520aac02c8b8b0c0e282c23f80d08137267c02c80231242003c50c8a150556027c4a484c9142e001c50d87670eca086c03a89b909d619f404d85830bfa029402c817b09d6285c33e80071436113440a84490bb2241c10086d6814b0d2c523827509760b6413f85670c9608e413b86f91515027e011805909d6285c33e809f0c720a2c3c4409f942a02a401182ab001e286402c817b09d6001c50d809f0a8a2e2c10e81b703821ce204fc059004624840078a19099228544dc84eb0136267c50c84c9000e286c50b867d0b06223425a809f1062203c07f87190f4d026e05482ab14321d2c3ee860718c2088c0e081cf01c20d2c237845f141901d60118a150556003c50c8059124210fc18c880b12921e6c264827502aa1a9c2df400f80b2008c49080071436285c3c188650d32003c50a4023907a001c50d839f18ca0ae42f687e71942055c1da85d118f230642ca89f117de221450b8d9118561afc03a8db90f0628646be840707de285454d8e070136) (ReplayFast.packedGroup 6 0x271411f8a1508ce017c07f80350a6e1bd40cb8125000e004c50d87d90a6e1d9c37a887113ce1e544e28a550eca19f406385cd0f92048409888f9131a289a098ca1b000e21c44f38795138a295447a898d093d04b64d48950825304fc138412585161eb410489bf1206178c41688f500ae243c1ae859905ee0692090c8db0322084201ac02309fa285c003848714321f6450d887113ce1e542b3823f138a10fc04487670eca19f4063850109d60c5c0b480f10ffe124c4df80351262069408fc28b040a1f5c30080910d21017e01184fd142e001c2438a190fb2286c43889e70f2a159c11f843f011219f428084eb062e017c50d80070fb21d9c3b2867d01e215843e0405f892626fc01a828b040a024421d805f11b604743ff89310a4d04763b387650a6e182c4d140f5938e27a407a41178a0a2a9205ac9830169028650c839112b1013602081e7187e30f40f6842d0ce22f0c10a8087045e028454f804c81cb2eac0728162822b0d0c16b83690675043e072833681a728945e1837901a504364388a1a820f21c4410410594361e542c189e9125101a66bd8a190cba01a207ac75f1381013e279804e81df15ec3ac40e98ece0cca06dc4eb077d035e3af87cd0df627a4082867d184e262c34740cb8ebe1f3437d89e901960164046875f13d2041402c82870171032e3cb87730f39009e0138022809f260c020804e817f34ac39d84db111102d614384f30082233a059c85f142d02ae27580410361027e143804109d60efc05b809f0aad013e19f8419028a02dc0cf820a804f013c50b401380b2004c01383a107461ea2013c0b3142e19f402c80130df61ca450c8027056202fa013c059016602d405580130e52121450b8a310ace286443280071166001c52c87670eca15ec02c84fd13260c5c37d867d13ce24cc06380270e822dc44c68a7d124609dc50a846d121e22ac362866105d2289c5248687022a1f44258832904a20bc205ac01309de0162059c0590346004e05a8a170df602cc33e82b1017e28641c680b5142e02cc33e86fb0562008c46a805909d628540018993000e279c18b843f071e124c29f8a9301b60a2c2ef862d041a1d9c29b8013108a1ffc4be8526817f001c4f084d4816b02cc50b800713ce223c07f80278046009c02c84eb04fe1bec4c9831711aa035c50a8803087e0e341c789bf0a7e124c14180db04ea18b44cb8b370e8a1c9c16a81a7027e041a059c3970166285c065867d0ede02d439d8c2b1bee008c2e88007111e285c37d8a190e5a35ec6508b97107a319415c85fb02ae0c345718d3f1c0e17fc46a89e111fe34ac6068037113202fc350891d0562053463c89f1175a2fbc1b98a2b0a220b34130804910120eb41ee88af04ba02741de83c118321edc30a872f1306226c38a40bf9432001c42c88ff01ae03fc05f826e81af2864003885911fe060c0c2880c8197016418b8a15087e159429f80db01ae18b42a840bf8b06261205aca17016a28643a08006816b01644f2848f0922041c50a40b3942e02cc50a80b500b20c5c06e846700ce0d5c0bd8a6b091e124418c877f04e2125c07483c3119a06fa05ac00701661d0450b40b380b20c5c50c843f071a285429f80db01ae18b41ab4023942e1ec407a800700b219f405980b5018e1bec01185a70b9a08940658a67114e1f2447c89a9131a14f40c68787144d008e33e86fb0f6202cc2e687c9019608944c98007018e02d4011898d108a14f408680bf142a016407a80ef06220e3421f853f01b6035c31689aa821b229c47c89a9156606343c340bf8166194c0038a19116e23fc42c8628816b21cc32440b3816603bc3a987b10cfa28644938657033a15dc003885911fe016427583110ce626f44eb8955049a1bd452e80b5081a06442e6828106d2108c4538329086e043a059c67d00b203d408685a7000e032c45380c70f621bec2e687c901de1d4c3a884750652285405f8803151e263408b846b015202ca08dc0590622001c489821b18a2189c42a83710539043633e86fb0f6217343e4805917e603d422280ef0ea6285406582251326001c06383111872263408b88a7071a10fc29f811b01ae136449f85a50002043407f411b8cfa1ec450a805901ea2fcc188838d087e14fc61680d70c5a098a08bc993000e30e401188f9135206344a980ff0ffe0436158824c820f0e3424d40ff8a6a001a07ac749000d034650b86fb01a103be53f8a1681a32e6c03640bd855a2672059c57d05ea0ff40a980bd1689025e2ce8501096d01b650b806d012e286c5be8abc812f285c37d80d10166034450b806d142a2a1c1cd839d01fe09c4577827d015a025c07740b381660dea077ca1713261bec39b896d16ee2c3441a87f70516301c3c440d180da0e7450a839b038624fc275804101ea2312052c2ad160502766fb85ff01a1024e15686b680bb1e6402e406d813a285c30c8a170126285437d80a90afa11ac036809d01de024c50b86fb014a285c04986830b1229e2052c37b0f920104052406d8c8602cc036837a814b031c42c89930df61cdc4eb85890eee25b44f784f30da602945b840b3942e1a0c2c48a788127285c50a809301521bec04e858906aa15f423585130c860bdc036837b0d0a1fdc59c82a51501024e04e8749142e183c50a89930df6162407a89e113a62ce41bd810d0646)))) (q (q (q (ReplayFast.packedGroup 6 0x15942be80a908d6295c56f80c50cca00ba001ca170cfa01d450a800313ce002450c831100860a34022846b1429011605e8091002e006400d804b023219941b7804506be030c3a18b210c5a13d4368857d07be0fa40ae8351169d024650a80a9142a285c0018a1900860c444f38009017a033c1468a170cfa01d42be807f0c0a181c0178b5d019a0a6c2af86d114ea2c844c98ad880ff146c25c8057132613d4525822b04622f2c20480d28007285c33e8075019e002450a80a9035e11ac03f800301ba285c33e8075142a040c05480cf08d6002403f8a1910ca0384025809106de1dec24e832901ae23fc18040e18a76144c17b846b015215f43218a17007219f403a8c610c0a0ca406683a50da226d44c9894a81bb037450b867d00ea285408180a9019e11ac004807f14322194025809106de1dec24e832901ae23fc18040dd805e0a3423580a90afa268417384e307f21024207863c81af285c33e83a5136a0c4459086d1139d000e50c89c710ca15f450b867d027623ec3f889810326176c4a1893b049e09dc3cf83a5051e000c194853b18c101fe50a846b100a02a42be8565070a2b7c52b893d018a199403f40a586de0da401740398012121401c872b143101d650b875f00d71f341d2405388da0c4427e857b090a03bc20c80751226213c4288bf705ea02a42e783f91496014402580ed00a6116201cc089142e035c1888489142a0c8c22c8089142a0c8c004857b014a122450b886509fa12142ad85c30ada2fdc2b18271007203d44c780ef00d620543f0832d06c101ae07a806b0cfa0ea206bc0070cfa1c7c4f0883709a901ae37f80df09d6010413a806b067d033e0688022819b285c56d8a65149102460488a148137273c37786d10135026629b8a1a8123046408840898052285a01ac287028a0b9447b8ba0805f181414385f300e500a650a808908ca00bc064805f14360a1c0148a1908860e040468ab5006a026443d887110fa1bd42fb83290f9a27ac048409980be02243c9409181920a1c221808d156a11941c080a918c101562c08a44806b286404682870152286c17284c9152a09d401a8264805300bc0668029050e032450d88650f261d7c0488a1b08ca00bc066802910ca0b7c3c980550ece1d9414380a90192178c4088099160e1e540e185410b06050c1f98bb51416082c2138c03156a16b204cca1b10ca119401780cd00520b7c3c9805510220a1c054853704f209c40a1820b0226181411a86990c860e046018411069d024622380410642010427587950b06070c312822d01e501561ed802e805300bc50d8317072a0154432879300520244046809907b600ba04cc61f17a2033c11a8699176901561ca802f019a0a1c05484650192286c50c8443011a2ad404c8a1900220004438887d11ca0adc37a860500aa1d5453b8b5d06f502663c982e509922a5416983d280532194000802f050e032418b87650ece0b9429b8b390dea00a414380a908ca03242218ab509922a5413a87bd05c62aa45b940298052111c55a402990ca00bc232809910ca0e54017840105c623ec2f1860d0ae22d2c01488951499026613a8a9507b6105c5194089805e017c50d85670192272460889c714320a1c221838117420ce407285a080c3160c18488050c59017e01785a7062e11ec50a4055841618d40a184c901ce09c40678a468087237c0cb84d4806b041c50d402f800e008c18b80131436279c4388035142e121c2e28a190ace10fc11f80430a0a05ec275802f01be124c4668275029e074c50a4043942a141418b846701ba29ac02a82ab06de026201aca170026286c00387d90eca1d9c2438a19006a12241c580430f82048c50a40438046001c0098487143200d41c584891436279c43887950ace10fc275831701be124c3028205010a24fc1388c2d142900d60038013090e286401187d91436279c43887950ace08fc4e2843f0ece1d9433e80c709d60c5c01a816901e21ffc06f8493137e24c40d28605023d00d60038013090e286401187d91436279c43887950ace08fc21f8767006a0c5c29b81970dea28540218467051618ec4df8419152e20b2021c0131436001c3ec85370046121c3b386f513ce21c43ca89c50ace286421f867d018e13ac18b80430046205448180df062e13ac47f8a190926001c00987d911ae20842b3823f04ea0a0446d867d1436279c02f8183030a1a6c01188151206037c18b84eb11fe2864249827f04ea2b8400381710baa00d40b381650cfa1be408d8a1508ce31945cb883d05721dbc2fd85911a56220c39d8d3f1112091c6be88db018e30ac4f380d718f227c465085cd06ee2fbc3e48bad0ab228ac4d487bf02160b340d2860904820bdc130835b01c2202402b83e30dce306451d801300c1017e07f86210239010e2e687c9008608fc413819101be124c4df82bd0d19010e47a890f0b3222940d240138b4e004a01ac023062e001c4c984fd0a02285c063867d0112169c2158431085e165c26684c7046a286c3ec805f006a21c446c89dd1432279c3b380ff0a6e1bd44108a1504fe065c2b389c5071e010c33e80c70249010e2e681210f9204b413c84eb008618443128199025104b64d182110e2e04b2044ca170cfa001c06380230a0213f418b80131436121c3ec89e710e228643b2876713ba1e54044843f0ace) (ReplayFast.packedGroup 6 0x20d404c88f70089016e703805a812b0164020844f022a1bec4c987c51562011413a80e901d901160118ba10286023422782870082025416a8044811701cc37d8a19014a1dac5bb883501e204aa040c0730df61fca039c073104a2172039c081003e007400b831100e602940868b171432001c25d85690ad603b4192857f025e1db2039c0230102022c011802d050e0204043822f040e159c47e807301222dc461b408b9432022c04f80070866159c1178204813f008c1888afb013e23dc11f4045808a285204fc22f011603841db8a9514290206040810d013e28640788432813f020404f86468143008c275844f0082025c312409f8102043404880b5019a2dc448a890f114e20542f089810df60c44087828b0b9a29540fc40818102209442e40818102001c01184eb0082027c14386fb1326013c50c808d012e260c07282030176211204fc0070c4a113c0278a188103001c2758041013e001c011828709d601041888145045a02dc05584d30162078c06880a105da020449f40a18df6020c050805706b611ac50a40a188f20ca448c409f8c4a039c06b844f106e20d446e8a1901e204aa041c2cf142a027c0038909125e029c4c8882f08a6010406b8083105e02240528c3681072864041808d162e0d2c050828700820c5426f80b701b60112050ca3f0141029e14381430c5502860468287008a127405b80a7127d020e50c8023050e010401a80a1062a137c06d849d01050286046828700821bfc4d3847705aa0c9407d80450186028204fc82f017a02244d64085927e027a03ec07d018602142b280090e1102860c0809e806b023401a8a1a802b008456a401180220054050411f92061eaa04dc1810135016e02d80030db904760018af4821f008c4df40618ee2001a01cc10f0006018200cc0190071046e4bf817882270e14001898880db0c4402c401380260162011c06d0045013e0278a1a82232d4c50d4097812e286a065c0cb1435043e4f48a1a813b000c04e410b800619e2060c0030181041e00188a081ff000c46540f98006162a07ac003103d03ce001826281e3271c50d40ed8d6a286a074c3eb1435039e0b08a1a81cb0b9450d40e190d6286a06ec8651435035e5eb8a1a81a71d3450d40d18dfa286a066c83f1435031643d8a1a817b0bec50d40bb90fa286a05ac767143502964328a1a81231d9450d40298052285a047c059061e11ec06886fb0152264c02c876312ea01de279859f088e010419f836d06d61adc052400d8eb202a401c800d09f2181430380bb010e102c0494075964e2d72039ca1b0ece21b43c9406980ce1872031cbad1045013e027876501d1013e001815e805b121c003401b872e2fda001c0030dd2000c02c8287005a051c4c9808f1072000c016814700b20a1c05e8003005a051c0678059050e01dc4c98a1500362864432800505b2271c03a89c1012227a453180410e0214540d88135009e142407782151202112c22a81de809f000c067801b143221944e38059050e01d44e089e9005a051c531809100ee264c047800505b21c0428e804f1b7202d4615882f1a7e02fc39d8d2b18ca306415d82b90bda31e42c18d7b1bee381c2de8d91015211ac65089a1175a055c570818f00f230344f8856f00d2018c2d88072817b2c3450b86fb0a39023e02c897712da1c045864077800601640208287005a051c05e8003005a023c49c870100ed02f60d9831b142d023e00180bd105e20e402c80cf050e00b40a38a63018a006c50c88650006271c04740c584162bcc20c87b5018a0b9c1b08a14818b18145fc8b9f09e61c0403b408f80b223fc047404f9072016422388db011e013a05ec003017a1c043b540bd80060164143802d028e2c3432c4091800603f203ac003142e00b410c876716e21bec3b5402d942e000c0168839110100b6001802d09e6056c50b402d803628644e3800300b21a7c020802d067a0b6449d8a1710ca220450b8a19138e016441b883512ca14dc47f867d0c3e1a2c3cf4073875a0242031c73b1a7e34ac2e88bef14560b34632851100c60984396870c805b000c50b8b530006006c50c8865142e03d44e38059088e24044e0852500e601d421488ef060211b44f38a15015202cc1948b5d008e00b431b822d06b20014025878f04e902460ca866a80eb19f450b40738006006c50c8865142e271c4e089830b1a251433f401b942e2854067800300ea271c02c88650bd6051c34f8041089e0a1c0488565011a2c04039801b07ad01ce02c844f0fda02340398631008a032416a8c3710722a72048c0cf000601640468565017101d60018059019e15940468b01050e0e1450a809100120f5402080750089025e04680348123000c227805880eb033c0018059011a2bca022c49d1659010e07c8039802e006c3264009821e0f42001c089142e000c003800914321d3c52c40098072285c001800713ce2854499867d10e211044c986fb11aa031c067856506220024144823f008600240678003051200e450b800713ce285433e88710882264c37d80c70aca20541098449114e09144ab8837017a14dc24a89c30f12177c0b581cd0f762dc40bf829502de0d22021c9bf05160a0c2ef820d0f421d9c4c683290f92122c04b8599144e1ffc52f82970a6e1c5c53a83cf0539000e50b86fb019e00240018a1504da)) (q (ReplayFast.packedGroup 6 0x62a009c84910a2062a006c1030006001c0bd8421094d002e014800280131594588400591ce1cc2001ca15008a0154615800b00a231e44c9805900b634fc50b86fb0bfe017c2be80a9194214e40678c650ba20c144b4815715c63034030873b0e6e0c6c03189ef008200b451588e70026000c6fb80050e7601642358019015e03dc12d8e07003607940f481511af61154110803a800b001402f804500aa30ac0058ca10a72016c0678c65060a31e42e8896902ae2b8c0048d3f142e1bec028805900c2018c0168a2b181a1cec473873113261cdc4f780131b72000c6fb8533050e11ac2be844f089611546bd82cd00922aac07f8e0705ea003427c84b902a2013421240058e260cfc34b860706d60db404940038012016c69f805f1942015461580cf18ca0c140228c790ba225a40ab8c0d00c21cec50b86fb00a20164031802d1456239c0898d7b059a0124005853915c61cc44c9873713de004c6dc8aab07c6220441a846b005e042c07780050c9a010c59c851b000609f429140038006072a009c0a90afa016403b847b0025018650b86fb1326191202fca170df6264c3228d2a80b726b450b405581c60162028ca171102002406e8b77106a0264461404f8df61f343924045942e2cc458c403b859a030201bc03b023201c2019c5830f7100960128a16800b285c02c8a1508d60064002401b8036264c1b784530df621744a3401b80960dbc41c8825105e0d7c19f84f3097e1cda002c005003500be00b801f0cfa006a016cc7909cd002607e8008804b1bec0354023943211cc1c8807d04e100260048025142d00260118a190aca0164143808d017201640118a190aca0a1c3f68a19070a016450c8565011a113c0048275142e28644c98ab0804b19f40134021803600160028021004e00b4012802f000900b650c8565006600b42be8819037a0e141fa4033943202342b2838d08860022017c6fb058620bc0178029031500be013857d003e2d6458d839d073604044978084804b26b400240158df61a72002c03500660da401780151432009c1738037000a11ac50a400586ca0d8c01286fb104a010401382870afa0da442c800505a2285440280a900a209c413e814316e227fc0d981b1067e02b409a844b15fe292410e82ad0089009650a82e70afa02a448d83f916360092026c4af1c0d0116020823104562f2c5e184f1067d00de01a89830de2264c4ba4035802a2864013803510d221642be82e71236285201ac033005e005401a8037097211ac50a4037943200dc23688ff11dd00de013850112d620d441b828d142a1f8c2be80a900fd00d60138a53099603ca019c02f002a28640138033006a00cc00a8a19006e219c43189930c3500de04483a8806b00d41b4886910b215f445684b907f612fc3714035811223fc475403393261bec4b6402f90720c4437d899312d90056013844f011a159400a402d804e20bc48982f9170e2cbc50c88150aca0234004401b942a009c00d857d06260354047401b8036235450a86fb132627bc01380cf0c0a15f403a802d01b2286414d82ad10b21a5c02089d30ace157c2b1834114ea0b6419f8815148229b200dc01b11aa285437d8993005e34fc6dc8e07004e033c302857d00ea00b46bd807b0516033c6fb80bf1b221cec6958c65175a1ebc15c80e3104617ec50a899301b232840ab8c0d006e16c429982ad18562014054857d13de1a5c02089d30abe158c02680330e0e026c03040338e762eb43d782b90bf6055c6068037142a20146c88c1900f2042451582cd020e029c030402f804e033c49785b3014e0a1c5498a1905f21292016c565005d006e00d80270c0a285417a846b0df600b441c80cf0af601ec451828b001900b601380cf0c0a285437d80a9155a11ac17a801b0af600b43ac860704ea00bc14d82ad010e2a5420584130ac6264c12c896c805b264c4b6846b0d9e2b643f5401b8036009c2bd8605142a20bc019882f004e2664016403397ee20740548b2f155a213c42886fb00ca19a2016c57b122624d4474886f053e19d200dc6fb142a009c00d80350652141c2e6803301de228c3ad802c806b285401380c90af618143fd827502a602a41144033819209d423b8087088e18ca016caff00be1072013c0270066009c01688bf11b22dc404488808067286405289bb012202d40448b71110100b601380cf000e110c1c086fb061e264c46a80891562274c4408b77005a1f5450d402d892620d404c8097137623dc25d4027808a009c02a8033012202d45b888eb102a00b40198091016a2dc442e8045006600d450c8055012202d45b8804f110100b60038059005a01b408f84330546141427580df1432124c2b38a15047e1d1a027c09f014100d602280550066034c5688105012202d45b888eb102a013c4408041050e05ec18884eb133500ce039804100b613ac18886fb008a01540138c0f0f2628642b3844f006a00cc5d0814301662854051871b038603ac54640738c8e001a02dc04501c6016202ac10d01c6001a022cdb900e6020404580450222303a022c045018a01545bb809880ab35f404180591bee008c2e88c2b18ca0c1439d8d3f017e34ac5bb8095019604dc63c85ed1942018c05989f102ae2fbc50a8055181a28ac02d404580e6016404080410116113c08a80230df600d43e2876b16ee) (ReplayFast.packedGroup 4 0xc4454889930cfa008200dc0030622001c053804109d61bec4c98287000a1b3c3e6801b002a281c0278a15100a11ac19181c30c5a11641768451004a00040018007064611ac02b800509ba134c57f8039063e214c2ee4025816e00fc13a827f006601ba010c6fb0d9e000c01287e3058a05ec0ee401b8006001c053804109d6264c14380050d9e05ec0da82c1038a095450a80030a0a0014003880508d6070c57f8001063e0774139400d83c602aa002c67d000e038c00280cf18ca3284031802c800b1bec001801b000e15f401480751326001408b8a1506de00846218a48800b264c00580cf0afa00a403a8d9111aa1cec00180f91af634ac00d8d3f14560b346cc8007017e0c4450c85d118f237dc6328db9142a02a4235800d1492292c2ff806318561b4402b89f1098a1c9416e8377035a381c55c85590cbe001402e8b670a662aac3098641013900a6116822b046208bc00d88d50006001c014803d005613d428084bf17861892015c01b0006001c014831101ee2852014c003006a1812010c04b006d006e005800301f228642be88190026006437d8a4b0036002c00180f914320064009857d000e008443480f503ee07c40348a1508d6012c057863706521c84399802a8043235400d800b000600c406f401b8042001a00cc847109e))) (q (q (ReplayFast.packedGroup 3 0x1a004c00d002600040058859019e000c50b867d00820a1c2758127186e005422780090c4900564c9800113be1b2c00c4011819e28640088014800f000400588590cfa049c61b88a3000d006644a864e802b113c0114013805e285a006c8d5142d001e0298002800b000c4b38c368003285c50a801b000613f418880130df6001c0538993050e0bd400286cf0af21f34402846b06462b640e1845906ce00043618021028a00343924013802611ac50a4013801600143e680030d9e1b9433e801b023a286403380130fd6015c00180670029004e00980190e39006e002801b0b821b94199816502da1a0c3f140218006) (ReplayFast.packedGroup 2 0x20dc00788ff024e1bec4c98007111e2b140bf86cb0cb62dc43c581e10876120407c86288023005c00e801f008e14c42bd84a0801b000c07c8a18800b002c50b867d0df617341d28001018e000c0068859024e30dc2208005039a19fc10c80f90031003600180f91431002600183230022004c50b80090df6)) (q (ReplayFast.packedGroup 1 0x28540058a170cfa00040638993000a0ca43e687c9001a216408d84410b3200440058a17000a0024006811b0f920004063867d10b211042cc8003186e) (ReplayFast.packedGroup 0 0x50b867d004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a4080000000000800060000000000000100080a00004a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a4080000000000800060000000000000100080a00004a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080000000000800060000000000000100080a00004a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 58, 77, 79, 87, 100, 157, 158, 175, 219, 226, 229, 231, 235, 250] 0x40008a4080000000000800060000000000000100080a00004a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
